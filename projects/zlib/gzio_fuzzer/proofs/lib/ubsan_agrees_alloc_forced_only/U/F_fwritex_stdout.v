(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/F_fwritex_stdout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fwritex_stdout () := KReplay.lz_vm "#$KeI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z!sD/!sd$5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6Prelim7zlength!uB82eq00C!vB;3app!sC,5Lists7ListDef6firstn!uC<6to_nat!se;5skipn!sD,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Transitive!sVE8symmetry!sQE<eq_S!sT%icK!yxA2!xAv4znth!w@<3add!z@@2!sD=8po!vN%03!wb??eq_proper_proxyC4!tZ&!xS%4List<!y7%_!xW%35stdpp7tactics<f_equal_helpK!zX;1!s~+9micromega;Zify!t_&;rew_iff_rev!~G<3nat!{J43Nat!vF1!s\72!sEA!~$=3max!u2B5mkrel!|M=of!|M1!v9-7iff_sym!sc34Znat5Nat2Z7inj_iff!tSB6mkapp2!so+5!sn$8PeanoNa!vD+!t7Cadd!udEapp!sK68ZifyInst@!ug%_!#3=$_eq!tC>9is_nonneg!#4i;6!#5K$!v~<8max_spec!#5m8or00I!t|5:ZM!uT,!sw$!~/$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!#3>?3!u\N1!#5mA1!sr66VarMap1t!t88!sD,2I!sD?!wR75Tauto8GFormula08I!vPC7!sQ'0C!su;5eKind!#?G<uni!t\?4kind!u~8!t|36!sJF5!sJF3!sJF4K!v8L1!yd>5PExpr!zXF3Op2!z5?!#:/+!yh>!w0$1!t:I3!u+E!t8=6option!uNK5!t:E3!uqG2!zB<8B!wT&!sH6!}Q-CZ!sT$Checker_sou!zw?bool00K!sFA1!t@A=!t@0!sR6!}g&4find!#;+76eq_ind!#7h<ltb!#7h6!tw,8BoolSpec!#H|=3ltb!#Ez:3nth!#A<>N!#Ex$sym_co!#EyV?Equivalence_PER!sXE>eq_e!s[,!tl?@reflexive!#C1%!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!#H:HR!sU+!#@7=7add_0_r!yc89False_!z&;7!#Ee%!#DT6sub!#F]7!#?G$!#F]%!{F5!#A4-7!#E~%!zD=sub!#Bc?!sF/!#AF4;inj_sub_max!#<$?!#7YE4!#AG75!v^$!#;S,!v$-9n!u}4!sD-;!s@$_!#OU1!}`27nat_indI4!#JE$9bitvector;definitions2bv!#4E-!#@03N02!xL83not!ti72In!#N[i3Lib4Exec3evt!szn5Image5usegsC:!s}h1U@F_fwritex_stdout4Scan7scan_s!#K888!#M{$f!#Kv<>pow_po!#Hf'!{P<pow!yx84True!#7O=:pow!t''!w#m3Mem>bytes_at_bound!t+j1U:Printf_lib2zb!s}l!x,49zb_!#L\%!x&8!#<6$_r!#;n;!#@d&0!#A-C1C!}W@7Z_to_bv!#<?;map!#4u=8!#4u$cc!}c7:!#VM%map!#437!#3m$!sD$ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_!x|$!yyr2wa!sxr=!zs+rea!#CR25Peano2l!|^6!w5-6inj_le!yK85proj1I!x6:6Forall!#8]8=!sC%_f!s,$!sH76nth_I!#8\2!u''t!u%Dt!|Z}=split_at_znth!t6j6Common8PropExec5v!#Y$$!|Y?;bv_unsigned!#:CnStepF!t#'_!}f&_add_r!t5sD!t57!}T;5!}D$3Sem5alu64K!sN@5Instr5aluop01!wmz7alu!u%$!v6m8!wE$ast;sf_evt_step!#>nnFrame3mkR!v2{seg_romK!#C/C!#8yAD!y&'obligation_1!xcHinstr0:!vTn6MState2MS!tOA7Prelude4tree02!sSO1!#:4Y:fetch_word!#T>A2!t0Z8is_ecall!#Uf<prod00I!wcM!#V:=!sr$1!~dA7DecodeC:d!s-$_any!}:w8sf_congTK!vXY>machine_result01I!#?`Y!sn'state00!}qz6v_addi!}MA9bv_!#9k%!{DIzext!syA:bv_extract!#Nz?!|1L6BvBase@le!#C2$_to!|/$!#B@q3zxb!syrAzext!v''!u3$!#<br@!#6U&lit_sel!#Vq<!#X}+!x'?6!#=LF!x{+sext!z|z9b_add!t/n!~i0<sf_load_goal!#9|M6!sRHmsize!#@5k!u/0?sf_install!u7$I!#B=C4core00K!sOJ1!xiI9bvmap_se!wex7s!#V|$!w`N5!sRG;branch_cond!u`K6bv_eqb!#:/~1!{I{!ue&pc!#Z=<!uQq7ZBridgeBinr64!#L?'_lit!t4v6zr_lit!#cjD7!uv<6eqb_eq!tkj4Spec5Stdio=after_last_n!#h67mi!$5c<!sC$!#h2@3inj!$&>>7Inj_Z_Z!#h5?!tR6!$'r2!tu?8min_spe!#Z_7=!#jO%!$8F%!w$i!#Tq5C!w00_fou!#sK=7eqb_neq!#3`M8!#_L;trans!#;Fy8!#QC%i!#5-S2!#k<;4neg!#oB+4Bool!s'$=negb_true_iff!#~sE7!#r\>Bsubr!#r2%!#t83!#kl-iff!sn5>!sn+_Prop@not_iff!#vc6Program6Basics4flip!sD=imp!#u@?F!u+/!#usH@!sY1f!sS@5flip2!sH?Iiff_flip!#yL$!t'-!s\?N!#v&'_partial_app!$A,Niff!#vo,!~#68!#e`%0!#3Q>8sub_diag!sh7A!#f'$!sn&comm!#fQ=!$8F-!zb,>!zb$f!#w|$ff!#3U|F!#3U0app_non!#c^79!sC$il_l!t]}=!#<2-8".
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep SFModel MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Printf_lib F_printf_iface Printf_stdio_iface F_fwritex_gen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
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
      unfold zidle in *; transport_after_call usegs m mm MU WM end end.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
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
  ltac2:(KReplay.run1z (kr_t_F_fwritex_stdout ()) [] "#$'+p%1p%2p%3p'2g0000S10g000PS11O1Q11g000nS12g001IS13g001eS14f0O2g002CS15f0g002_Q11f1O2O2!s@$4:S16Q10Q11O1g004TS17!sw%51S18!s1&PS19f1O1f2O3S1:g0060S1;Q11Q!s?/<O3f2O3g006N!s{'Q!t-,O1S1=g007H!s8,f3Q!t?$Q!t:$Q19f2O1f3O3S1>Q!t0+!s:+?O3S1@g0088S1A!t2,=g008cS1B!t$,Q1@f3f0O6!t/'>g009RS1C!uK%:2S1Df3f2O2S1E!t:+g00;JS1Ff2g00;gS1Gg00<ES1HO1O2S1IO1S1Jf3O!s$$S1KQ1Kg00<jS1L!t^,KO2O9i205lemmapB0120g00=V!vQ1g00>7!s\,!s-'!t~%:O2S1MQ1MQ1<Q!u+$Q1Df2f1O2!t|+Q1Ff1Q1GQ!tm'NO1S1Of2O3!t+%TS1P!t/3pB1000Q1M!xq$>nQ16g00?YS1Qg00@8S1Rg00@OS1Sg00@nS1TO!u+'O2S1UQ1OO3S1V!xJ$1Q1F!tP'g00AMS1WQ14f!sQ$XO2S1YQ!s8$Q1NO2S1Z!tg$AjS1[Q1Q!sf$6Q1Q!sc$BOS1\!s|%O1!sD$Qg00Bo!t7'\f!s>$\f0O1O3!s_%f1f0!sy$CL!s1$2O3i211y!w;$1i221x!s1$2S1]Q1UQ1Yg00CoS1^!t/%!tS'!|V&DUS1_Q1\!s%'Fg00E5Q1SQ!u|%!u_%Q1P!sX$!w?'!v<&Q1Xg00EXS1`!sE$!t$+9Q11f0!tV%!s}$1!v2%f0O2!tl'ag00F=S1bf1f!t/&!}`$<OBQ1OQ1ZQ!s|DaQ1bQ1N!s%$!to%N!sg$<g00FjS1cg00GOS1dQ11!{_%eO1Q13!wd$\Q1eO1!y&$GoS1f!s;$I!s6$HQS1gQ12Q15!s<'!wY'W!s7'S1hQ1IO3O2!sO$3Q1IQ14!sO,hQ14O3O2O2!s['Ff3!zy/iO2!sO$fQ14f!s_$!tA,f4!t@1f4O2S1jf4!t>,f4!t=0j!t=2f5!t,$p-0!s%%!xb+Q1Cg00HkS1kg00IWS1lg00JCS1m!y$%JlS1n!sO$S!s%1T!#5%$oO1S1pO1S1q!u?%rQ!sa'KUS1s!s1%L>!s-&_!ug+tQ!s~&qO2S1uO3S1v!sa%!s?'oO2S1w!s4'TO2S1x!#3}$y!{Y$M=S1zO2!~|$kQ1l!sd'u!sm1!tz&2S1{!s?'s!s+$tQ1wO3Q1xO3S1|O3O3Q!sv;|!sB5y!s7$g00MiS1}Q1kO1!#5l$O3Q10!s6$g00NIS1~!ur%NgS20!z9&f1Q!s2%3O2S21O4g00OES22!#:%&OcS23g00PGS24!s;'Q2S25g00QQS26Q26g00R1S27g00RQS28Q!sQ&Q25Q!sG$Q!sB$S5S29!sB;YS2:!sB7f5O6g00T=S2;!sb:TaS2<!uR%ULS2=!vK$HO2S2>g00UoS2?Q!s<$g00VV!xg'2@!ud$W;S2AO7O7Q!tj9Q!tE9Q!t@$Q2@g00W[S2Bg00XBS2!#8o$4O2S2DO4Q2AO!shC>Q2?Q!sS+O7O7g00XeS2EQ26O1Q23!sd9!w+8!u;YDg00YGS2Fg00YnS2G!uQ%Q!uD&!~{+2HO3S2I!uNI!w7&ZQS2J!sg+K!uc$!sh'!w;[IQ2B!vQ,Q!yO:6O6S2L!t4%!vjB!vSX!tS$@!tSB7O6S2M!tQ/!s{@!w@%HQ2>O3!vI$K!vI'8O8O8g00[6!sf,7O2S2Ng00[Xf0f2Q1Pg00\JS2Og00\jS2P!#70$!s6$]Jf0f2O2Q2PO3dg00^!#7I$4f1O3O4S2Qi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#<6$7i284__x3!s4$8i294__p!sP%9i2:4__p!sP%:i2;4__p!sP%;!#8g6gQ12f!#?M$1!u9$!#9c+2!#9c,f0!#9b,!#;m-i!sH+2Q1i!#;a-i!se$f5!sZ%!s:%!#:s$2Rf7!#:d+!#B8'f3O2f4O3!#CB$!s+2126!s+$7!s+$8!s+$9!s+$:!s+$;f0Q15f7Q1\Q!#>:$8O2!#@E$!tl$3!u6$!#<X%7O2f7f3f1f2f4f6O9i2<7__arith!wE$<i2=2z1!s2$=i2>2H!s2%>i2?2z0!s2$?i2@2H!s2%@i2A4cstr!s4$AO4Q1Vg00^US2SQ1QQ1R!#B<+9f!tf$S2T!s@$!#JY'!#J%+3O1f4O3S2U!#G:+4!#9;$V!sL%f0f4!#9|$i2B1n!xM$BQ2S!sr3!tB'?O3S2W!#Kv5Q!t2+2Vf0!sw%C1l!sw$Cg00_1!xu&g00_SS2XQ15!y/+!x?$!#M{$`7S2Y!s?&O3Q2Y!w7%2Q2OQ!s[%!#@I%2R!ui86O1f7O3S2Z!t]'OQ11f1Q14g00`TS2[!sP/Q14O4n010!s#$20000!ui22Z!v>%f1Q15f5!u$&c!y2&!~:$\!#DF-2\O1O2!|,-!#>'$!#={&!#=_%1O2Q!#=U%!#5E;!#:-BF!#6[-!#69{>!t1&S2]!#6<:3O6!tQ/!sK94O6O8O8Q2NQ2Q!#4j$!#4^$!#4U$!#4M$!#4%$!#3y$!va-5!#3<$!~\-1O2f2O2f4!~<:!~0&f0!y;88O1f9O3S2^!{~'4!xd3^!#Bz&5f8!~i,9!~i%f8f2f7O5!~A%!}a%i2D1H!u0$Df0!y#'!#Go$6!}V$_!z3&Q1TO2!s2&O3g00a0!#TJ0ak!s61b]!#TW+O3!u<,7O1f8O3S2_!{Q'[!s@/!{A$S2`!uP3_O3S2aO3!s[1_!s^&!#G`$2b!sf+cQ2a!tu$cNS2d!sR$!tk'!s-%!w0$CS2ei2E1a!s4$ES2fg00d;S2g!t2$e!#6;$O1Q2g!sf3Q1=Q1=O4S2hO4S2ig00dbS2jQ2fQ!s4$eXS2k!sm&2hQ2k!sh6g00fOS2l!vH-4O4!u['O1Q2`Q2cQ2d!wQ$!s]'1Q11i2F7default!u2$F!uF'm!s/$BS2n!u'$QQ2m!x9%!u<21Q1!uz%FQ1=!s@$!s;%!#TG&!s-%O4S2oO4S2pO4S2qQ2jQ2nQ2q!uE$!t&$2p!uQ0!s}-2o!s@$!s}02l!s}&!u^&!x5$O!xl'Q2bQ1A!#8e&QO1Q1B!u0&b!y7'0O6f8f8Q!#Z%+f8O2!{q$4!s;$!#GH$O=Q2aQ2a!sN-Q2aO2O:O7!{U$0g00g>!{7'1Q2S!ym-TQ2Z!y_$!u2'!sh'!zr&f0!yu$O3i2G1z!sv$G!sY$!u}'!#Z/'f0!|Y&!sh+f0!#MR%1!~C89O1f:O3S2r!sO%!sI+f1!{a1Tf1!tq&!|7/f!#N^%i2H1E!wO$Hf!u91^Q1}!wK%3g00gb!tT0!s@%!t72!s=,!t=4!sr,O!#\|$h!#`@,Q!#4,$O1Q2r!sO'!#`<$6!sC+Q2rO2!s1&!sr'2S2sO3Q!#>y%!sA%!v=':O1f;!#BE$!y<&f0Q2sO!#Ci$Bf0g00h^S2t!#5Q%;!#4c$:!s}%ug00i5!sq2!t^'2u!so$g00iV!s9'!sm'<O2S2vQ19f;!sp%wQ1T!we&!#WV%g00j=S2xQ1\Q2vO1S2y!#W=%;!#eb$Q14O3S2zQ!#^T2Q!#^O-]Q2w!sB$!#Yo&2x!#^2%2i2I1m!u^$I!ud%S2{Q2yQ1af;O1S2|O2Q!#^19jZ!#^-+2{g00k:Q2v!sc$P!wL$y!vF%;O1Q2|!#\tHf;f;!#]Z%;!#]Z&T!}<$!#]-$4O2O<f0O4Q2z!#?a+=O2S2}O!#?a-}!#E~$fQ14f=O!#[[0=O!#[[0!se$~f=!#Hv,=Q!#[[,2~Q!#[[1>O!#\b+Q!we%!tX%@O2!}V%S30!tD1Q30!tE1!s7$S31Q30!#IY,30!tH/31!tH2!t;0A!t;$1!sD%!#]9+!#KV31!#[/BpO2S32!s:'{Q!#[t$!#Zt=!s/$32!sO&!sM9!#]e%Q1vQ1w!sM+S3!#:#$kQ33Q!#[D9Q1~!s_$!s+$!#DS$4O2f2g00ka!~,%4f1Q21O4!#DhC!#VsnQ2Fg00l?!s4$K!#V/$Q2JQ!#V,&1O2S34O3S35!#VpH@Q2?Q!sS+!#V[Y35!#V[1!#V@H!v7QM!tRB4Q2?!#GG+!u@>!#G888O6!t/H!#\c-!uXD!wAE!#JSL]!#JuZ!uf99!ufC!#LC%K!vo-!#Jr@:!#Jr$!s$%!#JxE!#@?$8i2J4__x4!s4$J!#K:/B012;i2K4__p!sF%Ki2L4__p!sn%L!#3w?!#5O,2xf!#f,$36O!#X#+36!#5L-6Q14O2f4!#X[+f!#<1$1f!#[5$2Q12f7!s9'!#;=$37!sU$37!#K$%!sL&;Q15f4!#Xs$f=!#XH7!#XTBJ!#MP-!s+$;!s+$K!s+$Lf0g00lb!tE&BO2Q13fB!#7_%5!s:+6!#Su&O3f3f1!#7_+CO2O1fB!#Xx$f<fAO>!#MV,=!#Xe$!#X_$!#XY$!#Mn&M2E!#Xk$M!s+$H!s+%!#rj%H!w?$!#A_&!#D55<O1f=!#J#&!#uV$O3!#E-,!#C%3!sN$2f1O3S38!#C0638O3O3!tN'i2N4rest!s4$Ni2O1c!s1$O!#?S$n10112C0002012012G12Cf0O1!uB-C!tL'R!#P1-!#WC%g00m?!uB&!#WY%TQ14O5O6!tQ&Df0O1i2P1bn200212P!#Wt%11000!s'$i2Q2b!vc%!|0%P!vJ0?!#Re&EQ2WO3O3e!ui&2Tf!#Ed$m]!ux/!$#L'4O6Q1Jf0O6!s|$DO8O2i2R2Hi!th$Ri2S1!s1%Si2T2cs!s2$To").
Qed.

Lemma unsigned_lit8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.

Section Scan.
  Variables (ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (wpos S l : Z) (bs : list Z).
  Variable POST : machine_state -> Prop.
  Hypothesis SRC : bytes_at usegs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.

  Definition scan_st (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x29da8) fc None m (seg_rom usegs).
  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evt usegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x29dc0) fc None m (seg_rom usegs)).
  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evt usegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x29de4) fc None m (seg_rom usegs)).

  Lemma scan_loop : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evt usegs POST (scan_st k a3).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fwritex_stdout ()) [] "#+jxp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g00?YS10g00n=Q!s-$0PS11g00n^S12g00oAS13g00ZQS14Q!s%1g00<ES15O1O1S16O1S17!s2%8O1S19O1S1:O1S1;g004:S1<Q!t&$BOS1=f2O1g00j=S1>p,1lf1O2S1?O3g000nS1@g001IS1Ag001eS1Bf2O2S1Cg002CS1Df2p,1lO!s;$Eg00o_S1Fg0108S1G!t6%;gS1H!tv%VVS1I!u+$!t|&JO1S1KO1S1Lg0060S1M!s[%5PS1NQ!tb&3O2O1p,2bsO3O3O1S1Og010OS1Pg011cS1Qp,4POSTg013:S1Rf4!s[$3S1SpB1000!s+/i202a3pB1120i211k!s1$1S1Ti221npB0122Q11Q1;Q!vK$Q1=g00@nS1UO1Q1?O3Q1EQ1Og00iVS1V!sL+Q!sG%!u+%4O2S1WO3!sD'BQ1WO3S1Xg00AjS1Y!s<$1!sE%O1Q11f0i231x!tO$3!s>-!v1$14a!s9%f1f0O3S1ZO1i241y!sU$4!s[%S1[!tU,1f0!sq'B!xT$EXS1\Q10!tG'!u%%=!sP0!s1-0g00>TS1]!sP%f0O1O2!t6'^Q1U!uJ$!sD%BO2S1_O<Q1W!s%$!s<%WO2O<f2O4Q1Xg015?S1`Q!x{$!xp+a!s6'I!s%-!sB&b!s,%cO1S1dO1S1eO2S1fQ1D!tH$aO2S1gQ1A!s4$eO2!s?%g015gS1hQ1a!s<$S1iO2!xn/S1j!s['!si$kg016DS1lg016`S1m!s`%f1O3pB0!yG$52Ha!up$5S1nQ1kQ1l!si'!t'/!sF$op-0p-!w'&g009RS1pg00HkS1qg00IWS1rg00JCS1s!sI%KUS1t!s1%L>!s-&_S1u!v$%2S1vg00JlS1w!sC%@OS1x!xT$O2S1yO3S1zQ!sC$Q1UO2S1{O3S1|g00M=S1}O2g00MiS1~Q1qO1O3S20g0000S21!s8$g00NIS!{[$g00NgS!xx%1O2S24f2Q!s5%2O2S25O4S26g00OES27!z`$g00OcS28g00PGS29!s;'Q2S2:g00QQS2;Q2;g00R1S2<g00T=S2=Q!sQ&Q2:Q!sG$Q!sB%aS2!u{&XBS2?!yv+2@g00UoS2Ag00l?S2B!sL%ULS2C!sL$!ym&2S2DQ!s9&I!s9+EO3S2FO4g00W;S2GO7g00XeS2HQ2;O1Q28!t_:S5S2I!sB;YS2J!sB7f4O6S2KQ!u]9Q!uX$Q2Eg00YGS2LQ2DO4Q2GO7O7Q!t`+!t$95O6S2MO8S2NO8g00[6!sM,<O2S2Og00[Xf0f2Q1]g00\JS2Pg00\jS2QO2Q1<Q!s6$]Jf0f2O2Q2QO3dg00^6!w3%f1O3O4S2Ri264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|9$9i2:4__x!#39$:i2;4__p!sB%;i2<4__p!sB%<!|@/!#6,,>f0!zB%SO3Q1@f3Q1Df2f1O2O2f5!~'&2T!}5-9!s+$:!s+$;!s+$<f0Q1PQ!#8p'Q1Rf8f7O2O3!}x%f8O2f8!#9^$f5O6i2=7__arith!uK$=i2>7__sat12!s7$>i2?!s7&3!s7$?i2@3Hn0!s3$@i2A2NI!uN$Ai2B2Hk!s2$Bi2C2H!#9S$C!s+$!#6f$1Q10Q1T!ui$!#9e+Q1xf3O1!#9d117D!u?$1mp,1Sg018bS2U!#;_$1p,3SRCO5Q1@!uO%p,1SO2S2VQ1Ag00;JS2Wp,1S!#:l$GOS2XQ12Q13Q17O1S2YO1S2ZQ!sw+O2S2[O1O2Q!#6J%HQ19O1S2\O2S2]O2O2g00^US2^Q10Q2[!u@$@Q!t?$Q!t:+!#9,$Q!sW%!ui$2f0Q2XQ1!#=i%2S2_g01:9S2`!tI'6!so6Q2_O1S2a!ss+g01;]S2bg01<;S2cQ21Q2ZO1S2dO1S2eg01<]S2fQ2dg0051S2gQ2ZQ!#68%Q1M!s4$NQ1>!#=I%!uY$!#34%hf6O2S2iO1S2j!v3-3O3S2kO2Q2e!|V$ef0Q!t1$Q1pQ2Zg01=?S2lQ2Yg00:2S2m!s`$Q1>Q2hf7O2S2nO2O2Q1~!t{&oO3S2pO2O3i2D1o!vA$Dg00>7S2qQ2dQ2e!t0%O1S2rQ2rQ2k!t;%Q!t6$Q!t1'2i!t#$!sw%sQ1]!sc%!|,%Q2rO2Q2b!v'$1=eS2tQ11!ux$1!sn%f0O2i2E1z!tP$ES2uQ1M!sD$j!#BZ%S2vO4S2w!ud$<!t+$!vp/f0O3Q2pO3i2F1l!sl$F!t@%Q!t;+2uQ2g!{J$!wL&2v!#3q$x!s{+f0!sk$!sf%g00_1S2yQ2iQ1B!z0$_SS2zQ1D!s9'!#<w%2i!sD$`7S2{!sA'O3Q2{Q2n!sN%2PQ!s_%!wR%8O2S2|!#9Q%}!sl'|O2S2~!uU'!u,<!v8%!yS%2hf:O2S30O1S3!#E~&S32O3O4!wo1PQ11f1Q1Bg00`TS33Q11Q!sY&Q1BO4n010!s#$20000!x;&O3f1!u,,9O2S34!up&!#EQ-xf<O1O1S35!#EX&!td$6!#EX'2WQ1=f<O1!{N,Q36O3S37Q!#Ed7!#Cr$!s9,[Q35!#D[0Q2Wf0!|E-38!sA%S39!t:&O1S3:O1Q!#EON^!uC&Q3:!s^'!sa+x!sa&39g01>AS3;f<!uM+!#F$&<O1O2O<O<Q36Q36!s?&36O2O<f8O4S3<Q37g00FjS3=f=O1!#CT&!s3$O2S3>Q3!#3x%3?!y2'aO2S3@Q1fQ1jQ1nQ1oQ1`Q1aQ2\O2S3AQ!#Ed'2\!#Ed&Q2]!#ET13B!#Do&m!sb%!#E?+!uw$5S3C!#E9/!sh0!sF$D!#;w0!#C]$Q!#CS%Q26Q!#Bx%!#@b9!#?{AB!s+-DQ!#B_%!xQ,EO3Q2EO3S3FQ2LQ2@!#@G%!#@E+NO8Q2OQ2R!#>u$!#>i$!#>`$!uX$9!s+$:!s+$;!s+$!#>@1!{R$1>!yq/f!tJ$G!~$&!#>2E!}wQBO2S3H!#Pt-!}q1!tE%!}C$!#>u%BO2fB!|u$8f?O!u[%=!#>_$!#>T&G!#>e%4!s7$Gi2H!s7&5!s7$Hi2I5cstr!#>x$Ii2J4cstr!s4$J!#?4&K1H!vA$Kf0!ze+34O2S3IQ32!xc$!}S$]!s1'f0!#Ci%!s@'!u`1;O2S3JO1S3K!uc&!#7^$!~\'!s]:=O2S3LO1S3M!#58'N!s`$!w0B!#Dz$!vk0!#5N$!t%+>O2S3OO1S3P!#5`+!w5+i2L1E!xE$Lf!to?<O2S3QO1S3R!to&!|#$1O1O3g00gb!y%E!sU'!t}8!un&!tk1g00hA!t`,!#@f%O1Q3N!su'f0O6Q1<!sC+Q3NO2!s1&!t@'2S3SO3Q!#B#%!sA%!uT$!v0&O3O2Q1!{;$10f0Q3S!#;f%2f0g00h^S3TQ2_Q3PO2S3Ug00i5!se1!tQ'3U!sc$!#90&0Q!s_%!vd+?O2S3VO1S3WO2S3XQ1U!#96&g00AMS3Y!#Hi$Q2aQ!s2%3VO2S3Z!#@c$BO3S3[Q1Y!#7Y&<Q1!zv$=!#9=+0!#VY$Bo!#:6%1=f!s>$!#DY$!t<%0!#X4$g00CL!s1$2!uh&!#X7&3\Q3!vG%1!tV&1>!sO&2i2M1m!sN$M!vD%S3]Q2a!sQ+f0!#Wn'3^Q!ue%_O2g00CoS3`!#9g&!#:M+g00jZS3a!#:U&=Q3]g00k:S3bQ2_!t&$]!ym$aO2S3cQ3WQ3_Q1\!se$!sn+N!#;+/=Q3^g00F=S3dQ3VQ3V!#:F&VO2O<OB!#YX&_O<f0O4Q3[!#>/2B!#<N$e!#>/&@O2S3f!#>/1BO!#>//fO3S3g!#>/Ke!s?/!#=l$!tD&hO!#=lUBO1Q3h!#=l=Q3;fB!u,+!#=g&B!#=g+fQ3f!vG'fO2O<f>O4Q3gQ3=fCO!#=_,C!uf%?Q3@g00GoS3i!zy'hfCO2S3j!xb$HQS3kQ1@!#=F%3j!#6=$!yn+3jO2S3lQ3j!}=%@Q1AQ3j!#B`%!sO%l!{`$!{i$!|/,hfDO2S3mO2!sJ$!tL+af0O2S3nO2Q!tG0n!tG3nO2S3oQ3n!tG/n!tG0o!tG7a!#S%$!vZ$!#@:,3AQ3BQ3CQ!#>~&!s%/!x3-!s%+pQ1qQ1rQ1s!s5$w!wq'!s%5U!y%%pO1S3qO1S3rO1S3sO1S3tO1S3uO2S3v!so03tO2S3w!s:1sO2S3x!s:1rO2S3y!s:1pO2S3zQ1t!s:$vQ1{O3S3!s'$|O3!s$%Q1}O2!u;3!tS+3wQ!sQ%!sM8!t#+3vO3S3}!s[,!tU0qO2S3~!so&!t@;!sc43~!sl'yQ3{!t}2!#`1&!s;&!#CZ'!x<$!#`0&kaS40!#9T$!#`'&5O2S41O4f!sR+!s=$4O2S42f3!s5&6O2S43O4O4!#DQAg00RQS44!#DV8!#^L7!#]E:8O6S45!#EJA!#`;$JO2S46Q2A!#EU&!s=%!uR$7!s4'bO2S48O3S49!#^q,I!#FgT49g00W[S4:!#FC-!u;99O6S4;!#`+0!#H&8!vRh:O6S4!u5C8Q2AQ3F!u{E!t29;O6S4=!t2G!v<+!uvG!xVA@Q4:Q!#f++!#lZ'4>O2S4?!t6&S4@!t5_g00YnS4A!u8$?Q3EO3S4B!u@$F!#Ks3!u<V!za&!v4'S4C!suDI!vJ\E!t4+D!x8;<O6!uHb3E!t:$D!v<h7!v<$!sr'S4E!#iGB=O6O8!s$1!#PNFi2N4__x!#DF$Ni2O4__x!#DN$Oi2P4__x5!s4$Pi2Q4__x6!s4$Q!s+$!#Q-%i2R4__p!sj%Ri2S4__p!sj%Si2T4__p!sj%Ti2U4__p!sj%U!#</G3kQ1@f!#HI$1f3!#iG$5O2S4F!#=h,4FQ1BO2f7!#=\$!sZ$9!sZ&6!#Rg%2!#T/,4Gf3O2S4HO3S4I!sm$f:!sV,BO3S4J!#>>$AQ1B!#8B$K!#DA'f7!#D<,1>f4!t`%LO3S4M!sm&7!sm$!#gp'f7O2f?!sw&!sb%f7!#?j&f7f8O3fC!#|V4!s+D!#Tj0N!s+$O!s+$P!s+$Q!#U&-!s+$R!s+$S!s+$T!s+$Uf0g00lbS4NQ1DfL!$#u$!tx$>Q2hfLO2S4O!#Aj%DQ1BQ4O!u1+5!u^&D!#Ap+!wL$f7Q1=fNO1f5!sx%Q2af6f8f:f;f<fIp,2L1p,3LENOD!#UP,G!#U-&V!#U?%!zz%Vi2W!s7&!{,%Wi2X3z!#mU%Xi2Y3H!s3&Yi2Z3z!#n$%Zi2[3H!s3&[!#U{$!#Us0\2E!#V;$\!s+$L!s+%!#LL%L!x_$1!|~%!#S?<@O2S4P!#XI'Q1pQ!$#K&O3Q!#hQ%d!#Rp-f2O2S4Q!#@z$!#U+:AO2S4RO1S4S!#S?+S4TO2S4UO2!#T66U!#V&%2o!tE$Z!tH%!#^u%4V!t<%O1S4WQ4WQ4QQ4UQ1]Q2ZQ4V!#i\%4WO2Q2q!t%'lQ2YO1S4XQ4Xf2Q4T!#Nf&Z!sV'XO2!#S~$g00DUS4YQ4SQ1UO!#Sv'1f3!uQ%f0!#UW,!#T,%!sa$1!uq'U!vy&!uh&O3S4Z!sU$!sD$!sr%f0!sb&EQ2b!wY,!w:$2f1O3S4[!w{/!tN,Q1Uf0!tL/F!#Lu&!tL'4[!#WD&4Zf0O6!s@%g00@8S4\!uO'!u<,g00m?!u#-!#Q#$O5O6Q4Sg00g>Q4SO1!#7D$!#mf&oO2O8Q!#YBB4[!#Y=,4U!#X}%e!zV%i2]4rest!s4$]i2^1c!s1$^!#To$n10112F0102012112E12Ff0O1!{D%i2_2l!{\%_!s]$Kf0O1i2`1bn200212`000010211000!s'$i2a2b!sZ%a!s+$`!u8'xQ2sO3e!#o00Q2wO3g01>e!uV,!#no,5O6!#sD%2j!uz/!xd%4!sa$?D!v9-!#pO%!s^$!tE%k!tE%O8g01?bS4]!#x#%g01@gS4^!#uM&2iO2O!vu+O4S4_g01B9!#xV,!#tK+Q2i!sP'!#x\$!#V-28!#BJ$`!#V-&6O2S4a!#V-18!#V-/4aO3S4b!#V-J4`Q!#V-3!tD&c!#V-V8O1Q4c!#V-A8!u,+!#V-&8!#V-'4aQ4!#Z<&4aO2O<f4O4S4dQ4bQ3=f9!#V1-9!#<O$e!#V4$!#SC=!tV'!#k@2!#N8$5f1Q!#N^%O4S4f!#kUC!#DL9!$+lBDQ2LQ47!#BG'g!#C@-!#E1E!#lW,47Q!#lG$DO3S4h!sy+i!#l9O!v7,@f2Q1D!~-%S4j!#?s&!#@]%!yw-!#9B$k!#oH/!#l@/f0!#?k%>O2f!zu%;O!#jp$!#k5/!s+$!#<o%!s+$!#;q/Q2bQ10Q2_Q10g01CVS4lQ4\Q1NQ2n!|o-2!#aR'2g00>nS4mQ!sP%2j!sK,S4nQ2_!uK%2W!#Yp%2iO2S4o!#C0-pQ2aO2!#d<+4l!zv$Ag01D0Q4nQ4pQ!#bN6Q4Y!#bI+2Wg00E5Q2jQ4o!#b2EQ3dQ2i!~j$!#;2$iO2O<!#4n'!tm&!|:'!t{,qOB!#cR%3cO<Q!|00!{y+!#]\$34!#]R24O!#]R14O2S4rQ34!#]R-4!#]R-4r!#]R230O!#]KG!vF,!s%&!#Yh1!#\/&!#[|'!#Yh'3zQ1|O3S4sO3O3S4t!#ZS:xQ4s!#Z25S4u!#Z16Q42f2Q!#Yu&3Q11!#Hq$vO4S4w!~]C!#V0g7O6!#NUG!#x'-E!#Ry%x!#T@&6O2S4yO3S4z!#VTC!#ZqB!t>&!#S'+{O7S4|O7S4}!#Y:C!#UU_Q!#UB%!u['4y!#E+$!tT$~!#TY|4y!t4'50Q4;O7S51!#X|`D!u>$!#UX'52!#8,H!#XH%!#7y$S53!#U2/!#SjP!s+$N!s+$O!s+$P!#89%B012<!s+$R!}N<!#R&$5!#FE%0Q4H!~k&!#Rr'0!#Qf$54O2S55O2S56!#8<%!s3$7!#@#'f6!#4Y,58Q4LO3S59Q1@Q4Kf:O2S5!#Rb&5f6O3S5;!#7C$f5!#9b,6!$&i0!#QKW!#QE/f0Q1Df@!#Q'+4P!#Py/PO2!#n}%!sK%Q2af5f6f8f9f=!#PO%=!#:j,!#:d4V!s+$Z!s+$!#Oi5O4Q2[Q!$;?,O9!#E;%eQ4_!$9P%2sO2O3g01DRS5<g01Dm!wk'!#U8&0O2S5=Q1D!$&R%!$Ur$9O1O1O1S5>O2O2S5?!x_$^S5@!#LO&5!z%$1G!#M6+O3Q5@f1O1!vp-3S5B!#N/%5BQ5A!s2%g01ENQ11Q!su+p,3BYTO4Q5BQ2yQ!$6\%Q2zQ2}Q2~Q2{!s:'!$7@$!#9G&!$7@'30Q!$7y,!#9F$!uY&!$6<,!#}h&R!#QO,5C!$6:0S5D!x5%5DQ!uu%!$6C$3JQ!$696>!vF%E!#H$&<O2S5F!#H$1>!#H$/5FO3S5G!#H$J5E!#H$4!tD&H!#H$V>O1Q5H!#H$A>!u,+!#H$&>!#H$'5FQ5!#Q9&5FO2O<f:O4S5IQ5GQ3=f?!#H$-?!}o%J!#H$@!#Gw3!#Gl%!#<0+!#dv\!#lP+!sSB2L!$4b%5>O2S5K!#;P,!#6-8!yy,!~Y-!yJ&0!~;-!#F#G!wj$!$1b/JO2f4Q5Cg01F0!zv1Q4mg01FKS5LQ3R!#Ei%D!#B+&QO2S5M!#EY15L!xO$Dg01FcQ3RQ5M!#E&I3QQ3Q!#Vq&QO2O<!#D]-!xe0!xV+!#D]%V!#D]2V!#D4'3ZQ3V!#DR-V!#DR-3Z!#DR2!#6Q$!#DRT!#C?,!#BpE!#@0e!#?PD!#>\D!#>/K7Q!$UY-S5N!#=|~!#=|156Q57Q59Q5:Q5;Q1Df5!#<WzF!#f\2FO2S5!#f\/5O!#<a$HO1!sU%!#<a-C!#<ahO5!#P2%!}^$!#\c;!sU$!#\]'!#9}'!$N+&|O2S5P!#9[%P!#37%S5QeQ5Qg01GE!sN%34!#9b2;!#8D$R!#9b&9O2S5S!#9b1;!#9b0SO3S5T!#9bKR!#9b4!tD&U!#9bV;O1Q5U!#9bA;!u,+!#9b&;!#9b+SQ5S!#9b&SO2O<f7O4Q5TQ3!$I1%!#9_&<O!$1l'!#9\<!u0+!#O\1~Q1|!#O\%S5V!#O_+S5W!#[&7vO4S5X!#Z}Z!#:SE!#w7'!#Zz0!#JjVEQ2A!#[s+!sr,!#OD9i!#3xAhQ2L!#Ka+!#Ju$!#3qL!wI-!#EX&1O2S5YQ4!$6='f3f1!#t3,Q4H!|:%4Hf4O2!#3g3!#3U1f0Q2afA!|/$>!~U&5!~U-!#[|H1@Q3IQ1DQ34g002_S5Z!$\f+O2O2e!},%!#kw%!s?$g004TS5[!w<$!#j3$NQ34!#po1!~f+!#Y1$!#qI&2W!~O$!}o'!$Jo-3O3Q3<Q37Q!$Q%%3>!{NI!#B22!#bn,!yH@!#aO&2DO3!yS$!#Pe$hQ3E!#SW'!xaG!tV'!#4L$S!uZ$G!uZ-3!x+/f0!$M+$O2!wsU!#>q$6!t/$!$Oa,O3Q2b!tJ$WQ3J!#{D-1!x&3Q!w}/!$J#,!wx1Q!wx-f0!wj2!uj$Ef!$wm';O2S5\!$I<&!t;=K!t;:J!y5/5\!y$32bQ1;g01HmQ2lQ1:!#mO%!va%S5]O2S5^!sA&1>Q!$rr%!#Kf$_O2S5`O2!$g`&;f0!sk+Q5]!sV/=O2S5aO2S5bO2S5c!u^&`S5d!tQ%!s_/g01JJS5eQ1:Q5`O2S5f!#:z$gQ!sU7Q5_!sE%hQ5dQ1]Q1;Q5hO2Q5gg01K4Q5_Q5]O2O6!s\-!t'%^O2Q!t'%g01L[S5i!sv$fO2O6g01N@S5jg01NhS5kQ5^Q5`O3S5lg01OT!s6&2!$LJ%;Q5lQ5hQ1;eO3g01Q3S5mQ!$~X-RSp,2ra!tS2p,2spO2!vH$9!z,$2S5np,2gpp,2t!s'$0p,2t1p,2t2!wQ'H!%&a,I!s+-!$zh1!s;'4>O1S5o!#T>$!s$<2S5p!t/%!xn'q!s5'4wposO2S5r!tP&!x<%s!t^'LO2S5tf<p,2a4p,2a5p,2a6p,2a7!sy+SO2S5u!sY'BO2S5v!s4%!y7%wQ5^p,2s6p,2s7p,2s8p,2s9p,3s10!s+$!u|$3p,2t4p,2t5p,2t6OOp,1F!v9CI!s/1!s2%KO1S5x!u|/S5y!s,%z!s,%{!s?,|O2S5}p,2fcQ2HQ1;O1S5~!#vv%ShS60Q1QO1g01UGS61Q13Q18O1S6!$0N$I!wk4!tj5!u0>JO1S63!tw-64O!x02S65!s956g01UjS67Q62Q66O2O3S68g01V]Q5kQ!tv&!t+$9!tv&!yE$6:O1S6;Q67Q!s?%6!#5e&61Q!sQ+1KO1O1!sK-4!sK363O1S6<!sI&6<O2O3O4S6=!sh$6O1S6>g01WIS6?g01X^S6@Q1;Q!s+@g01YK!wH%6AQ2fQ1;!xy%2Q6AO4!s8+a5!s83t2O2!sp'!s`,s7!sN&O4S6B!s=+gpO2S6C!tN1!s\&Q5v!sZ&S6D!s9's!t'63s11!sP+E!$F|$!t-&raO2S6F!u\7!tj,a7!u:0Q5q!u889!u8-G!ue,0O2S6H!u8:^!tf+I!s9'c!t'7t4!sO+JO4!u9$5~!wh=!u2-!wX1Q5p!u288!u2-K!tD,!wD$L!u2:w!t$2tO2S6M!u263!u2+N!wC,Q5nO2S6O!u5>Q5u!t12r!xL90!u4+!tC,1!sQ,!ud4!zd54!w;8!zz'!v6%PO4O4!#5?7IQ!#4T+O2S6Q!#4Q$!#4I$Q!#4D%O7Q1]Q2cQ12Q62O1S6RO1S6SQ2fQ6RQ68O2S6T!#Gd$6Sg01Z8S6UQ1QQ5}O2Q6TO3d!sh$Pg01[:S6VO2S6WQ1!%'T$1[ZS6XQ68O1Q6V!sR'cg01\ZS6Yg01]:S6ZQ1!tp$[O1S6\!tI$[g01]fS6]Q!sD$Q6=Q6>O4O2S6^!t\&\g01^FS6_!t,&^O3dg01_7S6`Q1;!~m%`TS6ag01a\S6bQ6?!xG7BQ!~&,!}i'!#@j3>O2S6cO2O2Q!}d&!}W,GQ!|Y,!|@&f!|o$dQ!|#%S6e!|&6KQ!{+;!#;D$>!t<%AO4Q6MQ!ze&6OQ!xb-!xC;O2i2b1!$4z$bQ5jQ!#@8%sO3Q5cf0O5!$:-%!t;'O1S6fQ6f!$2A&3LO2S6gQ5b!#S@&;!#k2%6fO2S6h!#V>2?!#9M$i!#Ex&=O2S6j!#V>1?!#V>/6jO3S6k!#V>J6i!#V>4!tD&l!#V>V?O1Q6l!#V>A?!u,+!#V>&?!#V>'6jQ6j!s?&6jO2O<f;O4Q6kQ3=f@!#V>-@!#V>O!#Mq1!#Ub-!#wGHF!#Mq/!s='!#N0$!#z^$!$v=$!%<y'6mQ2EO3!#N?O!#Sz3!xV&f0Q4kO2Q2W!s3$f!$IH$!|V+2O2S6n!#N_2!#Se&fEp,1lp,1SO3!#NiR!$>?$1;Q4^Q6gO1S6oQ5cO3e!s=&!s5$!#HX$Q2^!sO&!{U'OO2S6pO1S6qQ1;!%6[0!#3<]?!#U#$!#39%S6rQ6FQ!~kX?!~k>S6s!~nC!#Mp%!#O@'bcQ6qg01dAQ13Q5oO1S6tQ61Q6tQ1BQ67!s/%!#DE$u!tJ$!#O6$2c!#B>%vQ2cQ2dQ6vQ!$>g'f0!$>S+!u4%g01diS6wQ2YQ1:g01eTS6x!s1%f=S6yQ2Yg01f[S6zf0O1O4O3S6{O2S6|Q5~i2c2bs!$BZ$300021112c00!t'+g[S6}Q!%3903VO2S6~O2S70O1S71O2S7!$qa&`S7!#Th&!#OU$6qO2S7!$G4&!uM8!wI&0O2S75!uX-!tq$!tk6!t;+E!#QN%6qQ7!z3$2e!s|3Q6pO2!vT/!%7$+!sP,!zg-VO2O1S76!$B\,7!xM'DQ1]!t116q!sN/8O2Q!%7},!vU3OO2O2S79!$G>$2S7:f7!#~6'7:Q78O!u;'!sl/70!%7D$7;O!%97&!vd-f0!vE<!{E%!x,44PO2S7<O2O!x#$=!uS+!vj%7!%?:&6vQ6dQ!sF+`Q1]Q6vQ7!|6$!z/&Q!z&$Q!y}$Q6zQ7;!yy%g01hnQ70O1O6Q77f0!%%b%K!w[&74O2g01jOQ6q!sJ$2WQ7!#~V$g01l0Q74O1O6g01lQS7>!y^%g01m6S7?!|I$:Q6uO3S7@O3S7Ag01maQ6qQ6t!s>$!vu%6vg01oB!ws'7A!$IF+dQ6{!uM$cS7BO5S7C!vM,7!$D@$7D!#52%6vQ7CQ7DQ6veO3Q!#V_-!#3X0r!#@B@Q76O2Q!#IA/!#3^@Q61Q!#Q|5!#Qd4!sA/IQ6:!#QE37E!s95FQ!#QS$7FO2O3S7Gg020cg021OQ6V!#PX%!#Q@-!sk$!sQ$H!sD36;!#Q4$uO5S7IQ6>!#7{3!v:=7!v2:!#VW5!#HD$zO1S7JO1S7K!uD,LO2S7M!#7D8S7N!z{$!#HD&7GO2S7!$[X%6SQ!#H?$6QO2Q7OO3dQ!#H/&Q6XQ7G!#H&-!#Ge&Q!#G`'!ue$O4O2S7P!#G`&Q6_!s^%7PO3dg022;!t0$!t_%!zK%!{;$76Q7@O3!zV+7B!}6&6aQ6Yg023_S7QQ1;!~N$Z!$0n&S7RO2Q6]Q7QQ7Rg024Hg025!#UR$;Q7Hf0!#<A[@!#<A07S!{;B!#6:+4P!#3Z$Q!#Qd;!#<sB@!#<s>7TO4O5!y1$!~p&Q!#81&>O2S7UO3!xm'!sM$mO4!%'x&!vm$bQ7NO2S7Vf0g025aQ7VO1O;!#:K%6~Q11!#?~?!v$D75!ur27T!{1&!zW;!#:e'!#3Z\!ux&~O2S7W!#3e5S7X!tQ>!#3h<!#^u14!sD4!#4$3!#^d$S7Y!#3k-Z!#3~2!s$3S7[!#46&[!#3c$\g027=S7]g027i!#466Z!#^'25o!#^K-!tP$!sF&13Q6:O1S7^!#3P+!#5v$S7_O1S7`Q67Q7^Q7`!tL%aO4S7b!#4p%!vZ&2PQ1;g028[S7c!}m$WQ5tO3S7d!#4T3!#bJ05yO1S7e!ui3fO2S7g!sb6!#5$-hO2S7i!$:?17j!#Vd<!#56+\O2S7k!#5617MO2Q7k!#563\!#56Ab!#56'l!#56/\O1Q7l!#56$9HS7m!zV$!|w$!|HS!#>S%<O2S7n!|S:f0!#T9:!|R$4!wl%Q7d!#6Y&MQ7?Q7^!s2$aO3O3!s?-UO3!vw-101Q7jg02:eS7o!si$LQ7fQ7hQ6>!y3$!$\;&7fO2!s1'hO2O9O4Q7d!tI$]Q2P!#FA$p!v{&!yB&n!yB$!%Af$P!sA0!um%!#DN'HO2O2!sS,!#M:jC!#7w/!wPH!ta+j!#F1$q!#7{^C!#Y]D!x%$f1Q7gQ!{X3!#67:i2d3HnlpB112d!%Cj%!vv94R!vv+S7rQ2QO3!#Vl&LO!$9j&1L!#tL&tO2S7sO3S7tdS7uQ7t!#8p%7!%15$!#__$2<FS7v!sZ&!vS2mO2S7w!vX%x!y%%y!tE$!#8;$f1Q1L!#yQ'PQ!sm+!w,$1LO2S7z!tu%!$n#$7x!tG+Q7vf0!sJ&{!sz/0Q7wg02<cS7|!s1%>IS7}Q7w!#\72F!#3d$~!#\7&DO2S80!#\71F!#\7/80O3S81!#\7J7~!#\74!tD%82!#\7VFO1Q82!#\7AF!u,+!#\7&F!#\7'80Q80!s?&80O2O<fBO4Q81Q3=fG!#\7-G!#\7I!$g%24!$2m|!$fi+83!$>OF!$F:/!$2N@!swHg02?cS84Q!#]n+aO2S85Q1:O3S86!t=+S87!$2mBQ11Q5?Q1@Q5YQ1Df1!%fa'!$2/+f0!}q,OO2fC!$,+T!}2$88!|q/7w!|E%89!~`&!y[%@!|f,!$i,$8:!sF&<Q!$wC'8!#er%S8<Q1Z!sX,!%V^$8=!sX$S8>!#f@%8>!sd&3f2O3S8?!$RX&2@F!t4%f1n20!#5=&12!s-%!{[%!%KC&8@!tq&8!$AC$M!s+$2S8A!v>-5OO2S8BQ1L!tv%C!}{&!s9$O3S8Dp,2FDfG!#4Q1!$A~$GO2S8EO2S8FO2S8G!#302I!}j%H!#30&!sV$I!#301I!#300IO3S8J!#30J8H!#304!tD&K!#30VIO1Q8K!#30AI!u,+!#30&I!#30+IQ8I!#30&IO2O<fEO4Q8JQ3=fJ!#30-J!#hAL!$71=!#33O83Q5NO7S8L!~7+8L!$<oH!tY'@Q!$[6%!%Ic&!}?+f2!|C%M!$<J4f0!xm$OfL!#g[T!#:a%8F!x{&!$5a;!%+q'HO2S8NO1S8O!$5K%S8P!%%b%0!%-E-!tc$!sT$Q!$5v'S8R!$77/;!#<Y-!tI>8E!$=@21L!t:,8I!$7#2!su9!tv'Q1LQ!tW%S8SO3g006!#l7$!{`%g007H!s0&2@fS8T!t'%1Q8T!v29I!$>S,!tn6!v&&IO2S8U!ty0S8V!t>$cNS8W!%,8+1i2e1s!xL$eS8Xg00d;S8Y!sG-!uX-O1S8Z!u2'O4S8[g00dbS8\Q8XQ!s4$eXS8]!sd2!u`&fOS8^!sa&O3Q!ub&Q8Vf0O7Q8UQ8Ug00<jS8_!va$UO2O9i2f5lemm!&/e$ff0!$=b+5Z!w0%O!%:|-8`!tC+f0Q8U!#gE/0g02BFS8aQ8OQ2_O2S8b!~{$!#4t,0!#4t0!sg'2Q4m!sN/Q8bO1S8c!tI/dQ8Q!#5j,g02B]S8e!$W`%8NO2S8f!%[&$8g!s_/h!s_&!#6%IdQ8hQ3`!sS'!s%-2W!#5k:!s1,!sJ$!s%$]Q11g02C!~r&g02C]Q2W!%^E%!#Y%&!#9}%Q8cQ8g!#7/Q8bQ8g!${%7g02DAS8i!sh'=Q8eg02DaS8jQ8OQ8f!$],I8NQ8N!#7N&N!$],0BO<!w,'!s-+4qOBQ8QQ8!$]b&8QO2S8kO<!#;;2J!{W%l!xD1!#8@%!y:/QO3S8m!x,Ll!#;04!t9&n!#;0VJO1Q8n!#;0AJ!u,+!#;0&J!#;0+!v'$8kO<fFO4Q8mQ3=fK!#;$-K!#;$,!%^D-KO2S8o!$`k1!s7$!vL%!{_&oO2S8pQ8o!$`v,8o!$`v-8p!$`v3OO!%WS$2EDf0!|C&q!t7+!s9&!se'e!sI+rf0!t4-!%^j$!sL'rQ2a!t3%S8sQ8ef!%eG%8!%ZL$!%#\R!$V>4}!$~t-!%^<93u!~R%u!%$<HzO3S8vO!%['0!%]&:xQ!sQ%!%]&AwO3S8w!tz=8w!sY4xO3S8x!%^f$8y!tW;w!uJ-!sP$z!u%F!ut6{!ufA!%^P,8yO3S8{O!%^=8!sm+2!%':5!%'@%3f4!%6k+f2!s2-!sI+!s8%f3Q41O4O4!%'Vp!%%~I!%'#$7O2S8|!#O<,!%]MVyQ4:Q!sl+!tLG!%$h'!%]Wt4;!tOA8|!%]<J!sl?3F!$rbM!tA%!%]Kr48!#Tk'}!%-\`!$3+$8!%'d$8~!%]-P!wL:DQ4<!u]b4y!%ZV/!$nxH53!u50S90!%ZdR!s+$!$nz4!%ZD/!s+$R!%YaL0f5!#9;+f3f5!#9:&f0f3!#:E&!sX$8Q!%Y9%Q1AQ4H!#:r$!%Y5%4KQ4MQ!%,x$<!sh+8f!&5h+58Q1>f7f8!$6c%!$p?@!$pEH!%XC5!$pK$T!$pK&!%WT'hfTO2S91!s;$f7Q2a!%Wa&VO1Q2a!sY%!$pL%:f;fQ!$dw%?!#Ob,!$pH4W!s+$X!s+$Y!s+$!%-=?XQ!#I<%g02EfS92!s6$!#OX&!$Z<%1Q8`Q8QO3eQ8TQ8SO1g02FHQ8PQ8RfDO3O6O2i2g3SP!%Wk$g!%Cj%d!s+$K!s2-!s8+01!&>1%PQ7rQ6VO3Q!#fc9Q7y!sF$!sZ$!#f44z!sc%!#ey5{!s]/0Q7wQ!#\y,89!s^%!zC&!#\n&8:!s=&FQ8;!#}}'9!s7$1ZO!t&'8=!sM$S94!#\Z%94!sY$?!sY'g02H6!#\SC!&%F&95!tV&9!$>+$4!s+$3S96Q8C!t#$DO1!#z;=!#nDMGO2S97O2S98!#nJJ8G!#n5'S99O4S9:!#n;S!tE$;!#n>B7i!#{cM!$[9=!s%$7_!#x=0O1S9<!s95=!#{=%9=O2O3S9>g02HWS9?!$Z}%!#zx%xO1S9@!#z{+!sq$!#{C+!sA+!#z^$!$>`&!#Le%!$>e%!$j2+S9AO4S9B!$0p/!vuUQ2Wf!$l;-2S9C!$'?<9DO4S9E!$`|<7JO1S9F!v<+2S9G!#{,E9>O2S9HO!#{,1iO2Q9H!#{,29>!#{,@!v2$O4O2S9IO!#{,,!s^$9I!su$!$Qm%!#{'8!{sOHO2S9J!#w<Z8N!#wx&!|&&K!#w<I6d!wi<L!{p&!w?;!#Um%!$Qb&9;Q!$<6'9AO3O3S9MQ9Cg02ICS9NQ1;Q9M!yC+!#u7%!}?$!yL-!sW&aS9OQ9;Q6t!sr$Q5i!ys06O5!#410!ya&!ty9!}kCI!}h6!s>6I!s%7c!}r'P!}},Q!~2/RO!~E4S!s95T!~X'T!}I%UQ!~S/!$eJ'1HQ!sd$!~K,!sA0R!sA-!~B$9QO1S9V!~S&9V!t'%WO4S9X!$<@6!znC2WQ97!$Q;+O2S9Y!zo099!z6%!~>%Z!$]{9!~6,S9[O2S9\!~9GUO2S9]!~929GO2Q9]!~94U!~9BX!~9+^!~90UO1Q9^!~9Z6d!$;%&9_!v+$K!$%RTQ2WfH!#6F0`!#6F=a!}['\!}[I8!}[-W!}[%bQ9YQ!}V&b!}V48O2!x_/!sR$OQ98!yg$W!}Q$!y&1!}R5Z!tp>!$8|BI!}X:!#<i7!s2$!}@%S9!}P$S9d!|u/!$641!s$5S9f!}@'f!|;%gQ7]g02KA!#<o+1IQ16O1!$8n-!t$$!#<q51HQ!tP$!sA&!$9%-1IQ!tr%!tF%h!$9'%9h!tF%iO4S9j!}[&!|X'!$9'%L3S9k!$-W%5qQ9CO3O1S9lQ5}!#<<6!s%'!$9'39mO2S9n!$8^19o!}DGgO2S9p!}D3\O2Q9p!}D4g!}DBj!}D+q!}D0gO1Q9qO3dQ!$8Y=!#4dGJ!{'/!#4a0!}[&!|Y'!$8cI9l!$8J%9\!$8c+9iO!$8c+9\!$8c69oQ7oQ9lQ9[Q5|Q9m!$8^%9!%e=&5|O!$8^&9m!$8^%9lQ2PQ!$8T'!xk0`O3!&cy&P!sF6!#3['J!#3[0r!s]+!$8c_2W!#@S-K!#330!#@ZYo!#@Z/!#6AXK!ud,S9sO2S9t!$9$J5}Q!{z3!$9$<h4HendpB112h!$9%'!wF8I!wF/!}g%u!$79-!$8z%qO2S9v!#PI+9k!$7G$!#75%tO2S9wO2O1S9x!$7T/p,1lQ7|!s,%}!s,$!#o-1L!~S%y!#xk&JO2S9z!#o91L!#o9/9zO3S9{!#o9J9y!#o94!tD&|!#o9VLO1Q9|!#o9AL!u,+!#o9&L!w'$<O<Q9zQ9z!|\'zO2O<fHO4Q9{Q3=fM!#oA-MO!$7Mz!$6^D!$5`$85Q13Q1dO1O3S9}!#`WJ!#cu?E!$8=/!$+R+!%BEE!ud$Df0Q1iO!&6p/1!#]~%CQ1Df2!$6l2!$6r,!$m-$3LH!&4V$!$+XT!#4X$~!#Xw'!{r$!{@$!{t&r!|Z$1S:0!|X/9!#pq$!sY1f0!sP%1!$@q09sQ7|!s+$}Q9s!|@3M!zz$:2!|@'KO2S:3!|@2M!|@0:3O3S:4!|@K:2!|@5!tD&5!|@WMO1Q:5!|@BM!u,+!|@'M!|@+:3Q:!$FK&:3!|@$IO4Q:4Q3=fN!|@/N!|@E!#e:0!#qt1!#u=31y!#s4$:6O!&Q>4!#qq1!#qB&!s632Q4vO!#qRE!#kBa!#k4%!%rx'7!$w-,!#k?W83Q2MO!%NYdLQ!#3@5!$DW[5!%uF':7!#l-DLQ!$C@,!#l%Y;!yI1!$?d&2Wf3!#=h,:8Q1>!'0P%!%O@$C!#kb$Df4!#4^%!%Xu'Wf!%Lv,S:9!sM$Q:9!#4g8!#k$B;!#jb$!%G>%Q1=fUO1!~z$Sf6f7fP!#5G$O8!#5BW::!#5B59s!#4h$;!#5:$5<!sH42WfL!#Cd/:<O1S:=!$EM'2P!sQ-M!sQ1>!#hi%100!&t\$PQ:<!#gy$:?!t9,:>O1S:@!#6<%!#g~%LQQ:<O1f0O4Q:?Q95Q96!#?p%2WfN!w>/Af1O3S:BQ1F!xB%!sL$:AO3S:CO1!%-Z+!%-R$!#E'+Q2WfO!u%1D!#EM1O!#EM-S:EQ!%-j4Q!#6R$F!#7p&OO2S:G!#7p1Q!#7p0GO3S:H!#7pKF!#7p4!tD&I!#7pVQO1Q:I!#7pAQ!u,+!#7p&Q!#7p+GQ:G!#7p&GO2O<fMO4Q:HQ3=fR!#7p-R!#A2d!#3R?BQ11Q6mQ53!%-d-!s=+47O3S:JQ6m!%-LI!wS+!y=/38!%-@$!y--0!#KU/!%-<%f0fW!&CI%!%-$V!#IF$:DO2Q1;e!s5'E!s5%S:K!%-$'!#f`2Q2WfP!{x/LO2!s\$!#N??!#\7$!#MRK!#wt$QO2S:MO2S:NO2S:O!#MbaQ!u+/PO2S:Q!#Mb=S:Rp,1FQ!%M6&!$n_9`fQQ:L!u58!t1$S!v<%!}|1R!|^%T!}|'!sP$U!}|2R!}|1UO3S:V!}|LT!}|5!tD&W!}|WRO1Q:W!}|BR!u,+!}|'R!}|,UQ:U!}|'U!}|$NO4Q:VQ3=fS!}|/S!uf$!tj+20!%9E7!#?>890!$',H!&7c/D!~#'!&7f%:X!}v+!%fBY!x4$38!&|1$2!#=s$<Q!&&L$>f2Q:!$%W0!%9B4S!#RV$=fUO1f2!&B}/!%`l'!t9%!$SHRg02M2S:Y!#B%UDQ2A!#B%+O6!#CkB!$T;,!#CA9!#BlH!'NI,!#BhJ!wO/f1Q38O3Q4N!#>[%8M!#B5/!$MD-:Z!#B5%Zf3O!%jr=!$UN%Qf2fN!wd'!$M#&0Q1NQ:SO1S:[!$Q9+Q:LO2S:\O1S:]O3S:^!y='YQ1BQ:SO2S:_!s4'\O2S:`O3!'+#?3\Q:[Q:_!$J7I:SQ:!%s:&:SO2O<Q:]Q:`!seK\Q:\!se'\!~4&!$F{$:\!$Fq1!s7$!uU%:`Q:\!$EX,:\!$Ff-:`!$Ff2!vL'PO2S:a!~g%!$H1-RO2S:bO2S:c!tA1bO!$H40!sK%dQ:b!tL/b!tL0d!tL+S:e!'#P/!wU$fO2S:gQ!~6,!s%%!$Du:~O3Q:6!#OX%S:h!sP&5V!s/&:hQ5W!$B_=!&Fs$!#Og$O4!%vN%!&Fkq!#MBA2L!&Q|0yQ!'?E+:iO!$>lF!#6Y$!sS+!$@/Y:i!$@/04{!$BIt!v'L4yQ:XO3S:j!uxH!#6#$!sS+!ux[j!&6eND!$C%<4E!$>yVQ!{Y/!|w/!&Vp$!#Q|,f!|M$!%&1%11f0Q:k!}%/k!}%%54O2!#3,11>f4Q:8O2S:l!se+2Q:l!se/l!}h-f2!#35+!s7&f3!$>h3!$>P7!#7X%Uf3f1f2f4!'DP&i2i2z!#Gm$ii2j2H!s2%ji2k2z!&-1$ki2l2H!s2%lO4Q:^!'>X%1NQ:MO1S:m!s4$F!&C>$!$b^'!&CG'O3O!'_M$!u+$!$eC;:m!$f%&:n!$cQ%:N!$cQ3Q!%{L/S:oO3S:pO3S:qg02MVS:r!$C\$i2m1A!us$mQ8Y!s:%g02NES:sQ:sO4S:tQ1Fg02N^S:u!sJ+Q:sg02OP!$DM'g02OnS:vO4S:wO4S:xQ2Gg02PL!sW+!sZ%Q?!s4%O2!s9$wg02Ql!s9%!sP'v!$j~$!v+$!$<Y%g02RNO4O8S:y!v`2!w$$bO1S:z!v9+{O3!sL3:z!vf1!sS,|!vf&!#Hg&!#8c$}!vs4R!vs2~O3S;0O3S;1O3g02SDS;!#7P$!x'&-!z#%FS;!#HE+!$gL+p-0Q8Z!w'%;4!t}%O1Q8WQ11Q;!zn&S;5Q8Y!s8%!sj+;4O4S;6Q8\Q;5Q;6Q8]!sH&;4Q!$go+!wm+T?O4O4!v1'O1O4S;7Q1LQ!$gZ$1LO2S;8Q:{Q;1Q;2Q10!$hZ'!sq'!u>&9!#?I'!$id,!s-'8ZQ8ZO4S;:!vY%!uC&0Q;9!uC';!uC$0Q!so-;:O4S;<!uC$;Q;<!uC$!sH$;:!uC-!t40^!s4'O1!uP'!t?%O4Q:z!uM$0Q:z!&q,&;0f0O;O;O!#4k$ff!&re/!y+%!y;&mQ:nO3S;=!s7&3TQ:m!$H=%:nO2S;>O2Q:o!#=6'1O1!~3/f0!}~+F!t3/!&$>%!st$:mO!&$+&!~+,;?!sw9!tm%!$qp'3TQ:z!t^'|O2O2Q!zF%@!#3H,FS;A!&eR%1U!#3|2!{k-f0Q!|8$!sc02!u,/!'LZ%Q!sv+8a!v-$_O2!s~9!sW'!t|-f0!ts&!t30!#G-+U!v5&8i!t%'S;BO2S;CO3S;D!#Be%1B!#BY+!#CB%MO2S;EQ8eQ;E!$br$;FO2O2S;G!#G;D!'Hu&Q;CQ;G!&g78!'JZ0Q3bQ:mQ;E!#G2JMQ:M!#G2&MO2O<S;HQ;BQ;F!t=9!$lF0Q8j!t=&;H!$kc-BO<!#]T%:cQ:eQ!#ER$8qQ8sQ!$ej$!#G0&f2f0O2S;I!#<@1;I!#G+1;IO2S;JQ;I!#<B,;I!#G+-;J!#HR4f3!'F1'!#8U'!$fqJ1{O3S;K!#G+$;L!sH&!s/+!$e+/!$c/&S;M!sN'M!sN,8{!sC&N!sb6!$dz'S;O!sb'!s/+!sW4!$ea+!#qe-zO!$e++S;P!sd'P!t=4uQ;KO!$f9A8xQ4t!#rP5!s$9!}>$!#Ix83!$eB-1f3!#J2+!#J,~!#J,?46Q4?O3S;Q!#IzM!sS+O7Q4|O!$dW~!$dW54?Q2AQ46!#HT`2DQ4:!sl,!tAG!#WU-!ujs!$&eB6!uj$!&n'E=Q4C!$fGG!sf950!tWBy!&FM1!t6C!&THJ2@Q!&HE-S;R!$dL{B012S!#5TA!#6z-4L!#Lq,4LO3O2Q55!$dH,!sB%6!$dz/2!$dz,6f2!$dz/!'?',>!#MB$!#N2+5O2!sl&f;!$e6&1@Q4KQ1D!t1$2O2Q5!+$O'Bf5!$e#E!$dyU!s+$S!'#:%>Q2hfYO2S;S!&VA-;S!s1$f5!$zA%AQ1>f5f!u5$BO2f3f5fY!#vk$a!#N[$f6fV!$e10i2n2z!%@;$ni2o2H!s2%o!#Nw$!#Nq$!#Nk$!#Ne$!s+$JO4Q;D!#Nk&U!#@eEf0!#JO2fO2S;T!#JO3S!#JO,S;UO3S;V!#A=1!t6+!#CL$W!xD$!#<`$TQ1L!#L5-;UO3Q4Nf!%0H'!tL&!$hY$LO3!z<&!#j&,!$6oeA!%EK&LO2!|^+X!}`C!#ga9;X!#g7-!&|B83!':X%!}^E!$%u'!|]&!vM%!s3$!t~$!#fL+f!#UT:;f0Q4N!#qI1VO2O2f1f?!#jq+!&gE+!#Q13!xZ&T!#P'/fQ!';A$!&]E-1!$AZ%!&]B$0000S;Y!sI$lQ1FQ;WO1e!#GxC1U!#Gq,e!#J,%8iQ:zQ2_!u-$!%rI+;>Q!$m-$!#K+'O6!'C<'Q;?O3g02To!z'$?O2O6Q3a!#Kf&g02ULQ:mO1O6Q;=g02V1!sq%!st+4!'<?$!s;&p!st$VW!s6'nQ:oO4O6O2Q1NQ:a!'pb$!th%O5!$G77PO!$G7/S;Z!sY,!s+$h!s24!s++012hQ!$'F%u!$mp-!$DM/x!$mp/p,1lQ!$;x,:0!s_0!$;_,:1!$nQ09sQ!$-<,:;!s^%!$-'':!$m|$!s4'>!$+v,!s:'<!%Kz$;[!s7'@!$,p,g02W5!$,C+;[Q8@Q8AQ:BQ:C!$+k<p!&KE$;\Q!$+D%!wx$!~m-!%FxE!~mE!#u]%D!#u]$;]!#A''!#=0F:J!$%I52DO3!$%F-!#qtU0Q2W!':?-!#{l'!yu-1!$%i$6n!$%]1!#ql3fP!~0$!$Bb'!$%E1;\O2S;^Q1;eQ!$%9,!s8$!$$m3!#~^%9n!#~^@!xC2!#rj%Q6hf1!tL+5q!$&c-LO2!&1b/5!&1N^;^!$Q4P:}O!$Q&2!$ix+!uaBp,2NFQ:OQ2^!#Yy2!#5@$!#;w'_!#W,+!x:$8T!#7%$B!sq&c!$yj%8T!sa'O!y%$5!#aj$EQ1_Q8TQ;_O1g02WW!t/0Q:qQ!#d3&!xg$mQ:tQ1FQ:uQ:xQ2GQ!#bG,!ta&!#<z,0O3Q!#`{$!#_~/!#`T'!#_F$;8!#\o/!#\m+!#XL-:mO3S;`!zo'BQ;E!#WeM!#Uy&!#vf+M!#vf2M!#Dk&Q;EQ:M!#jV-M!#U:/E!#U:+:d!#U+'!|w'!#u'=zO3!#TU+!$E]5!$&rD!#QIzxQ2D!$6#,MO!'k7R6O6!#s^I!tcAEQ2AQ!#6+4!#Ka$!$C~SB!+6=4!#q734G!+MK%!#Iy%4!#pl&!#61$3Q:Z!#5}+Bf2!#p1G!+6j,AQ91!#q,-1Q91O3!#AC$f1f2f5O7!#Av&!#HB+O4Q;`!#H<A!#b{%!}+'!#G[%!#GY3!%TY/!'SU%3!#AU%S;aQ!#B</aO1S;beQ;be!#br$!#?r&2O3O6!sc$g02YH!&n$,6O2Q:Q!#B/-!#?wQn0112`!'Xa$01!'X['!sJ%`OBOBOB!s2$!%0>A!sn:d!sn'Q5eQ2YQ70O2g02YfQ6~f6!&e:$!#8^-7NO3eOBi2p3sfE!sc$p!#Bg+5]Q!&N~$!v:-!tl%!+UM$g!tr-gi2q2C!zo%qi2r4BYT'!s4$ri2s2R!'e5$si2t2BS!s2$!+V&$tQ1S!'\=$A!s+$B!s+$!+Rx/i2u2I!+;C$u!x_%f0O!#7w$2o").
Qed.
End Scan.

Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof.
  intros e k. apply ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells usegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at usegs m A p.
Proof.
  intros m A n bb p H E.
  pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite <- E. rewrite <- (firstn_skipn (length p) bb) in B.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)).
Qed.

Theorem fwritex_stdout_proof :
  (forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
     (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
     stdout_writefn_stmt get_so set_so) ->
  fwritex_stdout_stmt.
Proof.
  intros stdout_writefn_spec.
  unfold fwritex_stdout_stmt, out_stmt. intros St get_so set_so GS SS. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3.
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
  assert (BUFB : bytes_at usegs m RSTDOUT_BUF (to_bytes buf)).
  { eapply CB_prefix_bytes_at; [exact BUF|]. rewrite LTB. exact BUFP. }
  unfold zlength in *. unfold file_cells in FC.
  unfold OUT_stdout. destruct (Z.ltb_spec0 OUT_MAX (zlength bs)) as [BIG|SMALL]; [apply implM_unr|]. unfold OUT_MAX, zlength in SMALL.
  unfold stdout_fwritex, stdout_towrite.
  apply (implM_updso usegs get_so set_so). rewrite <- ESO, ACT.
  apply (implM_rdso usegs get_so). rewrite GS.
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
    transport_after_call usegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then 172976 else 172568) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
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
    pose proof (rw_cells_transport usegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport usegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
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
    apply (rw_cells_split_CB usegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (F_fwritex.rw_cells_app usegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
    cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite firstn_all2 in BUFb by (rewrite length_skipn; lia).
    destruct (so_lbf_nl so) eqn:LBF.
    2: {
      apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      eapply evt_mono.
      { eapply (fwx_fit_plain ra sp gp tp t0 t1 t2 s0 s1 a0) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
          (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn (length buf) bufbytes);
          [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity | try lia .. ];
          [exact ST | exact MI]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      assert (GOT2 : rw_cells usegs m2 200184 [C8 (Z_to_bv 64 402392)]).
      { eapply (rw_cells_transport usegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells usegs m2 402392 [C8 canary]).
      { eapply (rw_cells_transport usegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells usegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport usegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells usegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app usegs _ _ [_] _)); split; [exact BUFa2|].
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
    pose proof BUFa as BUFam. change (rw_cells usegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)]) with (boxed (rw_cells usegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)])) in BUFam.
    destruct (0 <? after_last_nl bs) eqn:CI.
    2: {
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      apply implM_retb. apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
      pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48); (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
      pose proof (wmono_refl usegs m) as WM.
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
        { eapply fwx_tail with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m);
            [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
            | clear - LO GLO; lia | exact SPHI | exact MU | exact WM | exact MI
            | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ]. }
        cbv beta. intros ms' PO.
        destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
        unfold out_post, SR. do 16 eexists.
        split. { reflexivity. }
        split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
        split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
        destruct SSP0 as [GOTm GUARDm]. unfold got_ssp, ssp_guard in GOTm, GUARDm.
        assert (GOT2 : rw_cells usegs m2 200184 [C8 (Z_to_bv 64 402392)]).
        { eapply (rw_cells_transport usegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (GUARD2 : rw_cells usegs m2 402392 [C8 canary]).
        { eapply (rw_cells_transport usegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (BUFa2 : rw_cells usegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { unfold boxed in BUFam. eapply (rw_cells_transport usegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        {
          unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
          exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
          split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
          split; [exact FL104|].
          split.
          { assert (J : rw_cells usegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
            { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app usegs _ _ [_] _)); split; [exact BUFa2|].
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
      { eapply fwx_tail with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m);
          [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
          | clear - LO GLO; lia | exact SPHI | exact MU | exact WM | exact MI
          | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      destruct SSP0 as [GOTm GUARDm]. unfold got_ssp, ssp_guard in GOTm, GUARDm.
      assert (GOT2 : rw_cells usegs m2 200184 [C8 (Z_to_bv 64 402392)]).
      { eapply (rw_cells_transport usegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells usegs m2 402392 [C8 canary]).
      { eapply (rw_cells_transport usegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells usegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { unfold boxed in BUFam. eapply (rw_cells_transport usegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells usegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app usegs _ _ [_] _)); split; [exact BUFa2|].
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
    eapply (implM_evt usegs) with (P := fun ms1 => exists (k : Z) (a3x : word) (j8 : list byte) (m1 : mem),
        0 <= k < Z.of_nat (length bs) /\ i = Z.of_nat (length bs) - k /\
        ms1 = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf)))
                (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3x a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + Z.of_nat (length bs)))
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x29de4) fc None m1 (seg_rom usegs) /\
        rw_cells usegs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\
        munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono usegs m m1 /\ mem_inv usegs m1 /\
        stk usegs m1 lo (bv_unsigned sp + -64)).
    { pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
      pose proof (wmono_refl usegs m) as WM.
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
    transport_after_call usegs m m1 MU1 WM1.
    eapply (implM_evt usegs). 2:{ intros ms' H; exact H. } cbv beta.
    do 5 step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
    { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
    rewrite <- LFI.
    rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
    replace (Z_to_bv 64 (if so_first so then 172976 else 172568) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at usegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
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
    assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport usegs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
    assert (BUF2 : rw_cells usegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport usegs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
    assert (SRC2 : bytes_at usegs m2 S (zb bs)).
    { eapply (bytes_at_transport usegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    rewrite (ret_pc_even 171516) by (cbn; lia).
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
    assert (SRCk : bytes_at usegs m2 S2 (zb (skipn (Z.to_nat i) bs))).
    { destruct (Z.eq_dec k 0) as [K0|K0].
      - replace (skipn (Z.to_nat i) bs) with (@nil Z) by (symmetry; apply skipn_all2; clear - Hik K0 IR; lia).
        apply bytes_at_nil. clear - HS2; lia.
      - destruct HS2c as [E|[_ [E _]]]; [| exfalso; exact (K0 E)]. rewrite E.
        pose proof SRC2 as X. rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in X.
        apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X]. rewrite zb_length, length_firstn in X.
        replace (S + Z.of_nat (length bs) - k) with (S + Z.of_nat (Nat.min (Z.to_nat i) (length bs))) by (clear - Hik Hk IR; lia). exact X. }
    eapply evt_mono.
    { eapply fwx_tail with (lo := lo) (cap := 1024%nat) (src := zb (skipn (Z.to_nat i) bs)) (m0 := m2) (S := S2);
        [ exact FR2 | exact FC2 | exact BUF2
        | rewrite zb_length, length_skipn; clear - CMP' LZ; lia
        | exact SRCk
        | rewrite zb_length, length_skipn; clear - Hik Hk IR; lia
        | exact ST2
        | clear - LO GLO; lia | exact SPHI | apply munch_refl | apply wmono_refl | exact MI2
        | try (cbn in RA0; clear - RA0 HS2 HS2c LFI Hik Hk IR LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ]. }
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
    assert (SRC3f : bytes_at usegs m3 S (zb bs)).
    { eapply (bytes_at_transport usegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (GOT3 : rw_cells usegs m3 200184 [C8 (Z_to_bv 64 402392)]).
    { eapply (rw_cells_transport usegs _ m2 m3); [exact GOT2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    assert (GUARD3 : rw_cells usegs m3 402392 [C8 canary]).
    { eapply (rw_cells_transport usegs _ m2 m3); [exact GUARD2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (403520 + Z.of_nat (length bs - Z.to_nat i)) with (403520 + k) by (clear - Hik Hk IR; lia). exact FC3. }
      split; [exact FL104|].
      split.
      { assert (J : rw_cells usegs m3 RSTDOUT_BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat i) bs)); CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes)] ++ [])) by exact DST3.
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat with 1024%nat in J
          by (rewrite zb_length, length_skipn; clear - Hik Hk IR CMP' LZ; lia).
        exact J. }
      split. { rewrite <- (zb_length (skipn (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
      unfold zlength. rewrite length_skipn. clear - CMP' LZ Hik IR Hk; lia. }
    split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
Qed.
