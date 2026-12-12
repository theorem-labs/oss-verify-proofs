(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fwritex_stdout () := KReplay.lz_vm "#$SZI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u_25Logic2eq00C56Stdlib6ZArith6BinInt1Z6of_nat!sF<3sub!s}83and!s~>2le!ul>Z01!s`>tC!t?8notC4!s[&5Lists4List2In!t8@!vYH1!tA,!t%%7ListDef5skipn!v]=to!v]$99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4LibA5ExecF4evtFC:!t/sUnpW5AsanW4AImg5asegsC<!t5}@F_fwritex_stdout7CANSEC24Scan7scan_stK!}b@1!xo+9micromega;ZifyClasses7rew_iff!sMB5mkrel!y|88iff_refl!siEappK!}#;!{E=>pow_pos_nonneg!}/=pow!}/84True!}0>:pow!t'&!vk<4list02I!uZ5:ZM!ue,!t#$!xu$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!~a@3!t6K2!z=A2!u{N1!wCB1I!sFA!w776VarMap1t!uH8!sD,!xG7!sD,!t$75Tauto8GFormula08I!vPC7!sQ'0C!su;5eK!#<+/!u^3uni!t\?4kind01!t|F4K!t|L1!y`>5PExpr!sI8!st13Op2!spG4!sIE!z0=!v=%!y]=6option!zS8!v?35!sJF3!umI5!x]<8B!sq&!sH6!|4-CZ!sT$Checker_sou!y:?bool!#Aw-!sF81!t@A=!t@0!sR6!|&&4find!#=as3Lib3Mem>bytes_at_bou!t6v6Common<F_fmt_fp_lib2zb!#9W<add!#Fy;6length!#;i76eq_indC;!#>j~!#>j99zb_!ti>8!ti%_rI!|DC0!|fD!#DA;6firstnC!#In?7Z_to_bv!#DHtSpec6Prelim4znthC3!tV%7tactics<f_equal_help!u:;3map!y0<8ltb_spec!vd<8BoolSpec!#?n=3ltb!tM<nth!s_34Znat5Nat2Z8inj_succ!sJ>9i!#Ay'!xx79False!zf$!sE77!vC&!sC23Nat3sub!#K-6<!z6%_!#J/@3max!t@9iff_sym!uI>7inj!#F<E6mkapp2!so+5!sn$8PeanoNa!u:,!t7=;!v~%b_!t{$!t;48ZifyInst@!#P'$_!#LS$_eq!yI=max!yI7!#G8%or!#@^A!#=|F6!#:?H3!#<cD!#S/85!yI$!{8-!vw7!#634!s=,!yJ59n!yG4!s{67add_0_r!sh7:!#3s$_map!t/8!t'$!sD%ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_bytes!#;C{2wa!t&|=!#<G'rea!#?125!w/$2le!#E~7!|e/;!#PJ%_rev!|J>6inj_le!}}C!y>5!y{&proj!#Ir,!#9Q1Forall!tz-!xZ-=!sC%_f!s,$!sH76nth_InC!uy9t!uLDt!#=j~!#=j;=split_at_znth!#;w~m7z!#>{7!#OM,app!#Bxz8PropExec5v!y5%!#>~>;bv_unsigne!#Eix4StepF!t1'_!#@=%_add_r!t?}D!t?7!#4i:5Riscv3Sem5alu64K!sN@5Instr5aluop01!x3~!x3%7alu!u3$!#a1x!wd$<sf_evtF_step!w[x5Frame3mkR!vO~!vO&seg_romK!#jNC1!|%AD!yQ'obligation_1!y2Hinstr0:!vhx6MState2MS!tYA7Prelude4tree02!sSO1!#=zY:fetch_word!#SOA2!t0Z8is_ecall!#Tw<prod00I!wmM!#UK=!sr$1!#3=@7DecodeC:d!s-$_any!xfx8!}`$ast8sf_congTK!vbY>machine_result01I!#CXY!sn'state!ve4!#gk-!#5|~!#5|$6v_addi!~/A9bv_!#;0%!{tIzext!syA:bv_extract!#g@=N!|aM6BvBase@le!#GP$_to!|_$!#FT{3zxb!t'|Azext!v?'!uG$!#>1|@!#7U&lit_self!#PS;!#Lv+!xI?6!#>sF!yA+sext!{L~!{L%9b_add!t9x!#3i/<sf_load_goalK!#JbA2!#@$yExecF6acc_in!#A3~=rng_acc_litZ'!udC!#>?N6!sRHmsiz!#5yv!x@0?sf_install!xH$I!#G1C4core00K!sOJ1!|6I9bvmap_se!{$~Fast7s!#|L%!yO~Aeff_fp!|8%intro!vKE3eff!xZv!td-;sf!{4$conv!zjN5!sRG;branch_cond!x`K6bv_eqb!#AJ~!#AJ+1!#5n~!#5n$!uy&pc!#eq<!ue{7ZBridgeBinr64!#Te'_lit!t>~ge6zr_lit!#cvD7!v2<6eqb_eq!#X^+7!#^L%9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!$6$$!|quSpec5Stdio=after_last_nl!uJ?@reflexive_proper!sS?:respectfu!sz@I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!vyE<eq_R!sU=!t4,?eq!u_&!t`3!#i9+mi!#o<>in!#dmA3inj!#mb>7Inj_Z_Z!#j|?!tR6!#e/2!tu?8min_spec!#dm7!#qv%!#wd%!$;W}!#cp3C!zW0_found!#G+<eqb_neq!#8sM8!#h978eq_!}r$!#F~~pExec8!#^J%i!#:KS2!#e`;4neg!#w-+4Bool!s'$=negb_true_iff!#s=E7!|#?Bsubr!|c&!~i4!vj-3iff!sn5>!sn+_Prop@not_iff!#5s6Program6Basics4flip!sD=imp!#3q?F!u+/!#4LH@!sY1f!sS@5flip2!#5C?iff_flip!#8\$!t'-!s\?N!#4['_partial_app!#9BNiff!#5H-!~D58!#v-%!#wl?8sub_diag!sh7A!#vQ$!sn&comm!#vw=app!zb6>!zb$f!$#h$ff!#3r~!#3r3F!#3r0app_non!#s579!sC$il_l!#3$z:Stdio_pure=!#AM-8".
Open Scope Z_scope.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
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

(* [comment removed for export] *)
End CANSEC1.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_syscalls F_printf_iface F_stdio_write F_fwritex_gen F_stdout_write StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import MonadF RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow SysStepF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.

Section CANSEC2. Context {rc : runConstT}.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma zb_length : forall a, length (zb a) = length a.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_to_bytes : forall l, zb l = to_bytes l.
Proof. reflexivity. Qed.
Lemma zb_firstn : forall n l, zb (firstn n l) = firstn n (zb l).
Proof. intros. unfold zb. rewrite firstn_map. reflexivity. Qed.
Lemma zb_skipn : forall n l, zb (skipn n l) = skipn n (zb l).
Proof. intros. unfold zb. rewrite skipn_map. reflexivity. Qed.

Lemma split_at_znth : forall (cs : list Z) i, 0 <= i < zlength cs ->
  cs = firstn (Z.to_nat i) cs ++ znth cs i :: skipn (Z.to_nat (i + 1)) cs.
Proof.
  intros cs i Hi. unfold zlength in Hi.
  rewrite <- (firstn_skipn (Z.to_nat i) cs) at 1. f_equal.
  replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat by lia. rewrite <- skipn_skipn.
  unfold znth. destruct (Z.ltb_spec i 0); [lia|].
  rewrite <- (Nat.add_0_r (Z.to_nat i)) at 2. rewrite <- (nth_skipn _ cs 0 0%Z).
  destruct (skipn (Z.to_nat i) cs) as [|c rest] eqn:E.
  - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
  - reflexivity.
Qed.

(* [comment removed for export] *)
Section Scan.
  Variables (RNG : footprint) (ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (wpos S l : Z) (bs : list Z).
  Variable POST : machine_state -> Prop.
  Hypothesis SRC : bytes_at asegs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.
  Hypothesis RS : rng RNG S l.     (* [comment removed for export] *)

  Definition scan_st (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xc26b4) fc None m (seg_rom asegs).
  (* [comment removed for export] *)
  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evtF asegs RNG POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xc26cc) fc None m (seg_rom asegs)).
  (* [comment removed for export] *)
  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evtF asegs RNG POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xc26f0) fc None m (seg_rom asegs)).

  Lemma scan_loop : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evtF asegs RNG POST (scan_st k a3).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fwritex_stdout ()) [] "#+~%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g000OQ!s-$10S11g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17!s2%8O1S19O1S1:O1S1;g003YS1<Q!t&$43S1=f2O!s2$SS1>p,1lf1O2S1?O3g0050S1@g005KS1Ag005gS1Bf2O2S1Cg006ES1Df2p,1lO!s;$Eg006aS1Fg007:S1G!t6%7QS1H!tv%7oS1I!u+$!t|&JO1S1KO1S1Lg008TS1M!s[%92S1NQ!tb&3O2O1p,2bsO3O3O1S1Og009RS1Pg00;3S1Qp,3RNGp,4POSTg00<ZS1Rf4!sa$4S1SpB1000!s+/i202a3pB1120i211k!s1$1S1Ti221npB0122Q11Q1;Q!vQ$Q1=g00>\S1UO1Q1?O3Q1EQ!tY$?;S1V!sL+Q!sG%!u2%4O2S1WO3!sD'BQ1WO3S1Xg00?bS1Y!s<$1!sE%O1Q11f0i231x!tO$3!s>-!v7%@G!s9%f1f0O3S1ZO1i241y!sU$4!s[%S1[!tU,1f0!sq'B!xZ$@eS1\Q10!tG'!u%%=!sP0!s1-0g00AJS1]!sP%f0O1O2!t6'^Q1U!uJ$!sD%BO2S1_O<Q1W!s%$!s<%WO2O<f2O4Q!ul$AdS1`Q!y%$!xv+a!s6'I!s%-!sB&b!s,%cO1S1dO1S1eO2S1fQ1D!tH$aO2S1gQ1A!s4$eO2!s?%g00BLS1hQ1a!s<$S1iO2!xn/S1j!s['!si$kg00BiS1lg00CES1m!s`%f1O3pB0!yG$52Ha!up$5S1nQ1kQ1l!si'!t'/!sF$op-0p-0!w~+CiS1pg00DIS1qg00E5S1rg00EaS1s!sI%FJS1t!s1%G3!s-&TS1u!v$%2S1vg00H2S1w!sC%H[S1x!xT$O2S1yO3S1zQ!sC$Q1UO2S1{O3S1|g00I:S1}O2g00IfS1~Q1qO1O3S20g00JFS21!s8$g00JfS!{[$g00KDS!xx%1O2S24f2Q!s5%2O2S25O4S26g00KbS27!z`$g00L@S28g00LdS29!s;'MOS2:g00MnS2;Q2;g00NNS2<g00NnS2=Q!sQ&Q2:Q!sG$Q!sB$ORS2>!tX%P=S2?!yv+2@g00P`S2Ag00QGS2B!sL%QjS2C!sL$!ym&2S2DQ!s9&I!s9+EO3S2FO4g00RMS2GO7g00RmS2HQ2;O1Q28!t_:SOS2I!sB:T3S2J!sB7f4O6S2KQ!u]9Q!uX$Q2Eg00TWS2LQ2DO4Q2GO7S2MO7Q!tc+!t'95O6S2NO8S2OO8g00U>!sM,<O2S2Pg00U`f0f2Q1]g00VRS2Qg00W2S2RO2S2SQ1<Q!s9%Rf0f2O2Q2RO3dg00X!tj$1Bf1O3O4S2Ti264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|?$9i2:4__x!#3?$:i2;4__p!sB%;i2<4__p!sB%<!|F/!#63,>f0!zH%UO3Q1@f3Q1Df2!s9%VO2f5!~4&2W!}>-9!s+$:!s+$;!s+$<f0Q1PQ!#9#1Q1Rf8f7O2O4!~/%f8O2f8!#9s$f5O6i2=7__arith!uT$=i2>7__sat12!s7$>i2?!s7&3!s7$?i2@3Hn0!s3$@i2A2NI!uW$Ai2B2Hk!s2$Bi2C2H!#9b$C!s+$!#6u$1Q10Q1T!ur$!#9t+Q1xf3O1!#9s2X]!uE$1mp,1Sg00ZES2X!#;t$1p,3SRCO5Q1@!uO%p,1SO2S2YQ1Ag00[mS2Zp,1S!#:{$\JS2[Q12Q13Q17O1S2\O1S2]Q!sw+O2S2^O1O2Q!#6Y%HQ19O1S2_O2S2`O2O2g00\jS2aQ10Q2^!u@$@Q!t?$Q!t:+!#9<$Q!sW%!ui$2f0Q2[Q1!#=~%2S2bg00]FS2c!tI'6!so6Q2bO1S2d!ss+g00_ES2eg00_cS2fQ21Q2]O1S2gO1S2hg00`ES2iQ2gg00`gS2jQ2]Q!#6G%Q1M!s4$NQ1>!#=X%!uY$!#3C%kf6O2S2lO1S2m!v3-3O3S2nO2Q2h!|_$hf0Q!t1$Q1pQ2]g00aFS2oQ2\g00alS2p!s`$Q1>Q2kf7O2S2qO2O2Q1~!t{&rO3S2sO2O3i2D1o!vA$Dg00cNS2tQ2gQ2h!t0%O1S2uQ2uQ2n!t;%Q!t6$Q!t1'2l!t#$!sw%vQ1]!sc%!|3%Q2uO2Q2e!v'%ckS2wQ11!ux$1!sn%f0O2i2E1z!tP$ES2xQ1M!sD$m!#Bo%S2yO4S2z!ud$<!t+$!vp/f0O3Q2sO3i2F1l!sl$F!t@%Q!t;+2xQ2j!{J$!wL&2y!#3z${!s{+f0!sk$!sf%g00dGS2|Q2lQ1B!xb$diS2}Q1D!s9'!#=-%2l!sD$eMS2~!sA'O3Q2~Q2q!sN%2QQ!s_%!wR%8O2S30!#9`$31!sl&30O2S32!uU'!u,<!v8%!yS%2kf:O2S33O1S34!vJ'35O3O4!wo1QQ11f1!#@A$ejS36Q11Q!sY&Q1BO4n010!s#$20000!x;&O3f1!u,,9O2S37!up&!#E`-xf<O1O1S38!#Eg&!td$9!#Eg'2ZQ1=f<O1!{N,Q39O3S3:Q!#Es7!#D%$!s9,[Q38!#Dj0Q2Zf0!|E-3;!sA%S3<!t:&O1S3=O1Q!#E^N^!uC&Q3=!s^'!sa+x!sa&3<g00fFS3>f!t9'!#E[&!tF%2O<O<Q39Q39!s?&39O2O<f8O4S3?Q3:g00fjS3@f!tn$!#Cc$=f=!u?%AQ3@!#3x$3B!yx'dO2S3CQ1fQ1jQ1nQ1oQ1`Q1aQ2_O2S3DQ!#Es'2_!#Es&Q2`!#Ec13E!#D~&m!sb%!#EN+!uw$5S3F!#EH/!sh0!sF$G!#<$0!#Cl$Q!#Cb%Q26Q!#C/%!#@q9!#@2AB!s+-DQ!#Bn%!xQ,HO3Q2EO3S3IQ2LQ2@!#@V%!#@Q+OO8Q2PQ2T!#>~$!#>r$!#>i$!uX$9!s+$:!s+$!yG%!#>I1!{R$1>!yq/f!tJ$J!~$&!#>8E!}wQ!~c$K!#Q1-!}q1!tE%!}C$!#>u%BO2fB!|u$8f?O!u[%=!#>_$!#>T&G!#>e%4!s7$Gi2H!s7&5!s7$Hi2I5cstr!#>x$Ii2J4cstr!s4$J!#?4&K1H!vA$Kf0!ze+37O2S3LQ35!xc$!}S$]!s1'f0O!#4n$!s@'!u`1;O2S3MO1S3N!uc&!#7^$!~\'!s]:=O2S3OO1S3P!#58'Q!s`$!w0B!#E'$!vk0!#5N$!t%+>O2S3RO1S3S!#5`+!w5+i2L1E!xE$Lf!to?<O2S3TO1S3U!to&!|#$1O1O3g00gO!y%E!sU'!t}8!un&!tk1g00gn!t`,!#@f%O1Q3Q!su'f0O6Q1<!sC+Q3QO2!s1&!t@'2S3VO3Q!#B#%!sA%!uT$!v0&O3O2Q1!{;$10f0Q3V!#;f%2f0g00hKS3WQ2bQ3SO2S3Xg00hb!se1!tQ'3X!sc$!#90&0Q!s_%!vd+?O2S3YO1S3ZO2S3[Q1U!#96&g00iCS3\!#Hr$Q2dQ!s2%3YO2S3]!#@c$BO3S3^Q1Y!#7Y&<Q1!zv$=!#9=+0!#Vh$i`!#:6%1=f!s>$!#DY$!t<%0!#XC$g00j=!s1$2!uh&!#XF&3_Q3!vG%1!tV&1>!sO&2i2M1m!sN$M!vD%S3`Q2d!sQ+f0!#W}'3aQ!ue%bO2g00j`S3c!#9g&!#:M+g00kFS3d!#:U&=Q3`g00kfS3eQ2b!t&$!#B#$dO2S3fQ3ZQ3bQ1\!se$!sn+N!#;+/=Q3ag00lMS3gQ3YQ3Y!#:F&YO2O<OB!#Yg&_O<f0O4Q3^!#>/2B!#<N$h!#>/&@O2S3i!#>/1BO!#>//iO3S3j!#>/Kh!s?/!#=l$!tD&kO!#=lUBO1Q3k!#=l=Q3>fB!u,+!#=g&B!#=g+iQ3i!vG'iO2O<f>O4S3lQ3jQ3@fCO!#=b,C!|j%mQ3BQ3Cg00m:S3n!{#'kfCO2S3o!xh$m\S3pQ1@!#=L%3o!#6C$!yt+3oO2S3qQ3o!}C%@Q1AQ3o!#Bf%!sO%q!{f$!{o$!|5,kfDO2S3rO2!sJ$!tL+df0O2S3sO2Q!tG0s!tG3sO2S3tQ3s!tG/s!tG0t!tG7df1!}J%1!#@@/3DQ3EQ3FQ!#?+&!s%/!x9-!s%+pQ1qQ1rQ1s!s5$w!ww'!s%5U!y/%uO1S3vO1S3wO1S3xO1S3yO1S3zO2S3{!so03yO2S3|!s:1xO2S3}!s:1wO2S3~!s:1uO2S40Q1t!s:$vQ1{O3S41O3S42O3!s$%Q1}O2!u;3!tS+3|Q!sQ%!sM8!t#+3!t#$3!s[,!tU0vO2S44!so&!sq:!sc544!sl'yQ41!t}2!#`F&!s;&!#C`'!x<$!#`E&n6S45!#9Z$!#`@&5O2S46O4f!sR+!s=$4O2S47f3!s5&6O2S48O4O4!#DWAg00nTS49!#D\8!#^a7!#]W:8O6S4:!#EPA!#`P$JO2S4;Q2A!#E[&!s=%!uR$<!s4'bO2S4=O3S4>!#EV%O7!ta<!tC?4>g00o8S4?!#FI-!u;99O6S4@!t9%!#a{?Q!vRh:O6S4A!u5B=Q2AQ3I!u{E!t29;O6S4B!t2G!v<+!uvG!xVA@Q4?Q!#fA+!#lo'4CO2S4!#dG'4E!t5_g00o_S4F!u8$DQ3HO3S4G!u@$F!#Ky3!u<V!za&!v4'S4H!suDI!vJ\E!t4+I!x8;<O6!uHb3H!t:$D!v<h<!v<$!x:,J!#iYB=O6O8!s$1!#PTFi2N4__x!#DL$Ni2O4__x!#DT$Oi2P4__x5!s4$Pi2Q4__x6!s4$Q!s+$!#Q4%i2R4__p!sj%Ri2S4__p!sj%Si2T4__p!sj%Ti2U4__p!sj%U!#</G3pQ1@f!#HO$1f3!#iV$5O2S4K!#=h,4KQ1BO2f7!#=\$!sZ$9!sZ&6!#Rm%2!#T5,4Lf3O2S4MO3S4N!sm$f:!sV,BO3S4O!#>>$AQ1B!#8B$P!#DG'f7!#DB,1>f4!t`%QO3S4R!sm&7!sm$!#gv'f7O2f?!sw&!sb%f7!#?j&f7f8O3fC!#|k4!s+D!#Tp0N!s+$O!s+$P!s+$Q!#U0-!s+$R!s+$S!s+$T!s+$Uf0g010BS4SQ1DfL!$$8$!tx$>Q2kfLO2S4T!#Aj%DQ1BQ4T!u1+5!u^&D!#Ap+!wL$f7Q1=fNO1f5!sx%Q2df6f8f:f;f<fIp,2L1p,3LENOD!#UV,G!#U4&V!#UE%!zz%Vi2W!s7&!{,%Wi2X3z!#m[%Xi2Y3H!s3&Yi2Z3z!#n-%Zi2[3H!s3&[!#V%$!#Uy0\2E!#VA$\!s+$L!s+%!#LR%L!x_$1!|~%!#SE<@O2S4U!#XO'Q1pQ!$#`&O3Q!#hW%g!#Rv-f2O2S4V!#@z$!#U2:AO2S4WO1S4X!#SE+S4YO2S4ZO2!#T<6U!#V0%2r!tE$!#i<$g!#^{%4[!t<%O1S4\Q4\Q4VQ4ZQ1]Q2]Q4[!#ib%4\O2Q2t!t%'oQ2\O1S4]Q4]f2Q4!#N#&2]!sV']O2!#T+$g010_S4^Q4XQ1UO!#S|'1f3!uQ%f0!#U],!#T3%!sa$1!uq'U!vy&!uh&O3S4_!sU$!sD$!sr%f0!sb&EQ2e!wY,!w:$2f1O3S4`!w{/!tN,Q1Uf0!tL/F!#L{&!tL'4`!#WJ&4_f0O6!s@%g011?S4a!uO'!u<,g011V!u#-!#Q,$O5O6Q4Xg0124Q4XO1!#7D$!#ml&rO2O8Q!#YHB4`!#YC,4Z!#Y'%e!zV%i2]4rest!s4$]i2^1c!s1$^!#Tu$n10112F0102012112E12Ff0O1!{D%i2_2l!{\%_!s]$Kf0O1i2`1bn200212`000010211000!s'$i2a2b!sZ%a!s+$`!u8'{Q2vO3e!#o60Q2zO3g012X!uV,!#nu,5O6!#sJ%2m!uz/!xd%4!sa$37!v9-!#pU%!s^$!tE%n!tE%O8g013US4b!#x,%g014ZS4c!#uS&2lO2O!vu+O4S4dg0166!#x\,!#tQ+Q2l!sP'!#xb$!#V428!#BJ$e!#V4&6O2S4f!#V418!#V4/4fO3S4g!#V4J4eQ!#V43!tD&h!#V4V8O1Q4h!#V4A8!u,+!#V4&8!#V4'4fQ4f!s?&4fO2O<f4O4S4iQ4gQ3@f9!#V4-9!#<O$j!#V4$!#SC=!tV'!#kF2!#N8$5f1Q!#N^%O4S4k!#k[C!#DL9!$,%BDQ2LQ4<!#BG'l!#C@-!#E1E!#l],4<Q!#lM$DO3S4m!sy+n!#l?O!v7,@f2Q1D!~-%S4o!#?s&!#@]%!yw-!#9B$p!#oN/!#lF/f0!#?k%>O2f!zu%;O!#jv$!#k;/!s+$!#<o%!s+$!#;q/Q2eQ10Q2b!#88$7]S4qQ4aQ1NQ2q!|o-2!#aX'2g0187S4rQ!sP%2m!sK,S4sQ2b!uK%2Z!#Yp%2lO2S4t!#C0-uQ2dO2!#dB+4q!zv$Ag018bQ4sQ4uQ!#bT6Q4^!#bO+2Zg019DQ2mQ4t!#b8EQ3gQ2l!~j$!#;2$lO2O<!#4n'!tm&!|:'!t{,vOB!#cX%3fO<Q!|00!{y+!#]\$37!#]R2!#D='!#]R&7O2S4wQ37!#]R-7!#]R-4w!#]R23!sQ$!#]KD!vF,!s%&!#[&1!#\/&!#[|'!#Yh'40Q1|O3S4xO3O3S4y!#[m:}Q4x!#Z25S4z!#Z16Q47f2Q!#Yu&3Q11!#Hq${O4S4|!~]C!#V0g7O6!#NUG!#x1-E!#Ry%}!#T@&6O2S4~O3S50!#VTC!#ZqB!t>&!#S''51O7S52O7S53!#Y:C!#UU_Q!#UB%!u['4~!#E+$!tT$4!#TY|4~!t4+5Q4@O7S56!#X|`D!u>$!#UX'5!#8,I!#XH%!#7y$S58!#U2/!#SjP!s+$N!s+$O!s+$P!#89%B012<!s+$R!}N<!#R&$5!#FE%0Q4M!~k&!#Rr'0!#Qf$59O2S5:O2S5;!#8<%5O2S5<!#@#'f6!#4Y,5=Q4QO3S5>Q1@Q4Pf!s`$?!sz&5f6O3S5@!#7C$f5!#9b,6!$&o0!#QKW!#QE/f0Q1Df@!#Q'+4U!#Py/UO2!#o'%!sK%Q2df5f6f8f9f=!#PO%=!#:j,!#:d4V!s+$Z!s+$!#Oi5O4Q2^Q!$;E,O9!#E;%hQ4d!$9V%2vO2O3g019gS5Ag01:BS5B!wn'!#U;&0O2S5CQ1D!$&[%!$V8$9O1O1O1S5DO2O2S5E!xb$^S5F!#LR&5G!sm$G!#M9+O3Q5Ff1O1!vs-3S5H!#N2%5HQ5G!s2%g01:cQ11Q!su+p,3BYTO4Q5HQ2|Q!$6e%Q2}Q31Q32Q2~!s:'!$7I$!#9J&!$7I'33Q!$8&,3!#9t+1B!$6E,!#}q&U!#QR,5I!$6C0S5J!x8%5JQ!uu%!$6L$3MQ!$6B6>!vF%K!#H'&<O2S5L!#H'1>!#H'/5LO3S5M!#H'J5K!#H'4!tD&N!#H'V>O1Q5N!#H'A>!u,+!#H'&>!#H''5LQ5L!s?&5LO2O<f:O4S5OQ5MQ3@f?!#H'-?!}r%P!#H'@!#Gz3!#Go%!#<3+!#dy\!#lS+!sSB2L!$4k%5DO2S5Q!#;S,!#618!yy,!~\-!yJ&0!~>-!#F&G!wj$!$1k/MO2f4Q5Ig01;E!zv1Q4rg01;`S5RQ3U!#El%D!#B/&TO2S5S!#E\15R!xO$Dg01<8Q3UQ5S!#E,I3TQ3T!#Vt&TO2O<!#D`-!xe0!xV+!#D`%Y!#D`2Y!#D7'3]Q3Y!#DU-Y!#DU-3]!#DU2!#6T$!#DUT!#CB,!#BsD!#@3f!#?SD!#>_D!#>2K<Q!$Uq/5T!#>#~!#>#15;Q5<Q5>Q5?Q5@Q1Df5!#<ZzF!#f_2FO2S5!#<d/5!#<d%HO1!sU%!#<d-C!#<dhO5!#P5%!}^$!#\f;!sU$!#\`'!#9}'!$N5%30O2S5V!#9[%V!#37%S5WeQ5Wg01<Z!sN&7!#9b2;!#8D$X!#9b&9O2S5Y!#9b1;!#9b0YO3S5Z!#9bKX!#9b4!tD&[!#9bV;O1Q5[!#9bA;!u,+!#9b&;!#9b+YQ5!#f=&5YO2O<f7O4Q5ZQ3@!$I:$!#9_&<!uf$!#9\A!u0+!$'414Q1|!#O_%S5\!#Ob+S5]!#[,7{O4S5^!#[$Z!#:SE!#w:'!#Z}0!#JmVEQ2A!#[v+!sr,!#OG9n!#3xAmQ2L!#Kd+!#Jx$!#3qL!wI-!#EX&1O2S5_Q4!$6@'f3f1!#t6,Q4M!|:%4Mf4O2!#3g3!#3U1f0Q2dfA!|/$>!~U&5!~U-!#\#H1@Q3LQ1DQ37g01>]S5`!$\o+O2O2e!},%!#kz%!s?$g01@BS5a!w<$!#j6$NQ37!#pr1!~f,7O2!#qL+2Z!~O$!}o'!$Jx-3O3Q3?Q3:Q!$Q2%3A!{NI!#B22!#bq,!yH@!#aR&2DO3!yS$!#Ph$mQ3H!#SZ'!xaG!tV'!#4L$U!uZ$J!uZ-3!x+/f0!$M5$O2!wsU!#>q$9!t/$3!t//Q2e!tJ$ZQ3M!#{G-1!x&3Q!w}/!$J0,!wx1T!wx-f0!wj2!uj$Ef!$x,';O2S5b!$IE&!t;=N!t;:M!y5/5b!y$32eQ1;g01@_Q2oQ1:!#mR%!va%S5cO2S5d!sA&1>Q!$s2%!#Kf$eO2S5fO2S5g!$gl&;f0!sn+Q5c!sY/=O2S5hO2S5iO2S5j!ua&`S5k!tT%!s_/g01BFS5lQ1:Q!t1%m!#:}$nQ!sU7Q5e!sE%oQ5kQ1]Q1;Q5oO2Q5ng01C0Q5eQ5cO2O6!s\-!t'%dO2Q!t''pg01DaS5q!sy$m!sV$!uL$Q5pQ5oO3e!s5'g!s5%g01FPS5rg01G8S5sQ5dQ5fO3S5tg01Gd!s6&!sn-tQ5oQ1;eO3g01IMS5u!$mA2g01K6p,2ra!tz2p,2spO2!vo$9!zW$2S5vp,2gpp,2t!s'$0p,2t1p,2t2!w{'H!%'T0!${@$!s2+4!s5-!s8-4CO1S5wO1S5x!#Ts$!s$>2S5y!t<%!yM'z!s5'4wposO2S5{!t]&!xp%|!tk'LO2S5}f<p,2a4p,2a5p,2a6p,2a7!sy+SO2S5~!sY'BO2S6!y|&!yk$61Q5dp,2s6p,2s7p,2s8p,2s9p,3s10!s+$!v1$3p,2t4p,2t5p,2t6OOp,1F!vF4I!vF1I!vU:!s%$!vF$62!v35S63!s/'4!s</5O2S66p,2fcQ2HQ1;O1S67!#wd%LUS68Q1QO1g01N>S69Q13Q18O1S6!tp%!tU2!tp;!xM5!sD%JO1S6;!t^/<O!u/4=!s95>g01NaS6?Q6:Q6>O2O3S6@g01OTQ5sQ!tv&!t+$AQ1HQ!yP$6BQ6?Q!s7%!s{$2O3Q69!s8&1IQ1KO1O1!sK-<!sK36!v=$C!sI&6CO2O3O4S6D!sh$6O1S6Eg01P@S6Fg01Q_S6GQ1;Q!s+@g01RL!w@&HQ2iQ1;!x}%2Q6HO4!s8+a5!s83t2O2!sp'!s`,s7!sN&O4S6I!s=+gpO2S6J!tN1!s\&Q60!sZ&S6K!s9&5|!t'63s11!sP+L!$Gb$!t-&raO2S6M!u\7!tj,a7!u:0Q5z!u889!u8-N!ue,0O2S6O!u895d!tf+P!s9'j!t'7t4!sO+QO4!u9$67!wh=!u2-!wX1Q5y!u288!u2-R!tD,!wD$S!wD:1!t$2}O2S6T!u263!u2+U!wC,Q5vO2S6V!u5>Q5~!t12{!xL9!xv'!y|/1!sQ,!ud4!zd54!w;8!zz'!v6%WO4O4!#5C7!~y$64O1S6X!~P+2S6Y!#4Q$!#4I$Q!#4D%O7Q1]Q2fQ12Q6:O1S6ZO1S6[Q2iQ6ZQ6@O2S6\!#HO$6[g01S9S6]Q1QQ6!u-$\O3d!sh$Qg01T;S6^O2S6_Q1!%+Q$1T[S6`Q6@O1Q6^!sR'fg01U[S6ag01V;S6bQ1!tp$cO1S6d!tI$cg01VgS6eQ!sD$Q6DQ6EO4O2S6f!t\&dg01WGS6g!t,&fO3dg01X8S6hQ1;!~u%Y_S6ig01ZgS6jQ6F!xO7IQ!~2,!}q'!#AU3>O2S6kO2O2Q!}l&!}_,NQ!|a,!|H&f!|w$lQ!|/%S6m!|26RQ!{4;!#;P$>!t<%HO4Q6TQ!zm&6VQ!xj-!xC;O2i2b1!$5h$bQ5rQ!#@W%|O3Q5jf0O5g01[nS6n!$:|%!tC'O1S6oQ6o!$37&3OO2S6pQ5!$^i&1;!#k}%6oO2S6q!#W12?!#9U$r!#Fk&=O2S6s!#W11?!#W1/6sO3S6t!#W1J6r!#W14!tD&u!#W1V?O1Q6u!#W1A?!u,+!#W1&?!#W1'6sQ6s!s?&6sO2O<f;O4Q6tQ3@f@!#W1-@!#W1O!#Nd1!#VU-!#x=HIO3S6v!#Ng,!s@'2DO3S6w!#{Z&!$w?$!%>2'6xQ2EO3!#O8O!#Ts3!x\&f0Q4pO2Q2Z!s3$f!$JD$!|d+2O2S6y!#OX2!#T^&fEp,1lp,1SO3!#ObR!$?;$1;Q4cQ6pO1S6zQ5j!#If+!s5$!#I,$Q2a!sO&!{['RO2S6{O1S6|Q1;!%7c6!#3P]?!#U~$!#3M-!~|W?!~|^!$QH$`!#P9'\JS6}Q6|g01^2Q13Q62O1S6~Q69Q6~Q1!#C}$~!#vf%S70O2S71O2S72!v>$<Q2f!#B]$73Q2fQ2gQ73Q!$?l'f0!$?X+!u:%g01^ZS74Q2\Q1:g01_ES75!s1&nS76Q2\g01`LS77f0O1O4O3S78O2S79Q67i2c2bs!$C_$300021112c00!t'+aLS7:Q!%4D03YO2O2S7!tu$<O2S7=!#Qg'7>!#Ug%!#PQ$6|O2S7!{}%<Q!uJ8!wL&!v$$@!uU-!tn$!th6!t;+E!#RJ%6|Q7>Q2aQ2h!s|3Q6{O2!vQ/!%80+!sP,!zm-YO2O1S7A!$C^,7B!t=&DQ1]!t116|!sN/CO2Q!%9,,!vR3R!vR%D!$H@$2S7Ef7!$#8'7EQ7C!|N%!%8i&!sl&7;!%8L$7FO!%:?&!vd-f0!vE<!{H%!x&44U!|C$!z1$G!uP+!vg%7<!zB&73Q6lQ!sF+`Q1]Q73Q7=O2Q!z%'Q!y|$Q!yw$Q77Q7F!ys%g01biQ7;O1O6Q7Bf0!%&g%K!wX&7?O2g01dTS7HQ6|!sM$2ZQ7?!{z$g01f?S7IQ7?!%>r$!yK@!s_&7!$pd%!yQD!v2+7D!ux%J!#4u%!t297!szG!sj$g01f`S7K!{Y%g01gES7L!~G$:Q70O3S7MO3S7Ng01h0S7OQ6|Q6~!sA$!u\'g01i[!tI+N!$>V'2gQ7!#8p$cS7PO5S7QQ!u//!s5$Q73e!#]H&Q6}Q7A!v4$S7RQ!#\l,!{P,4UO2S7SO1S7T!}r,U!}r07AO2S7V!#9{&;Q7@Q!sT+!}3'7AQ7U!#\D%7AO!#YP&7VO2Q7HQ7A!xO+V!#sQ$7IQ7V!xJ'!#]@-7V!x7'7A!#9T+7R!s5&!v{%7AQ!vh%WQ7OQ7A!vc11;Q7WQ7A!#\3'kFQ6a!ux$0O2S7Xg01kgS7Y!#9y$O1Q6!u;$10Q7T!~&/ZQ1~Q7XO1S7[g01mJ!#:R&!#a4$Q7S!$C=2p,2RSQ4vQ2SQ!${@/!${1&!#@5`!#odO4IQ!%Q70!$q:V<Q4?Q6vO!$'`F!#AE$6v!$Kq$4?Q6w!#n{,!#nyZCQ2VO!$$J%f1Q2Zf1Q4MO2S7\O!$IX&7\!#F},2Zf1f2!#>S$!#nz<fH!#AB&fE!$KvTO:g01o4Q7XQ!y],O2O6Q5B!s;1Q1p!s7$ZQ7[O3O3Q!#cU4!#A0[A!#A0/S7]!#MZ@!~W/W!#;%$^O2Q!#Vr;!#AhBA!#Ah=S7_!#Ak?Q69Q!#`?5!#`#4!#eQ05w!#_`37`!s95aQ!#_n$7a!#B>$bg01oUg020AQ6^!#^{%!#_c-!sk$!sQ$c!sD36!$:j$70O5S7dQ6E!#F&2!w=D!#<l4WO2S7eO2S7fO1S7g!wL2!vZ+!#eN4!#W%+S7hO2S7i!#Ei8S7jQ1]Q!#Vw'7bO2S7k!#Vw&Q!#Vr%YO2Q7kO3dQ!#Vb&Q6`Q7b!#V]-!#V@&Q!#V;'!u}$O4O2S7l!#V;&Q6g!s^%7lO3dg020m!t0$!t_%!#:l$!#7b$^!#7b%!$T_'Q7PQ7g!vQ$iQ6ag022[S7n!z#$fQ2]!$@7&S7oO2Q6eQ7nQ7og023DS7pg023mS7q!x8$;Q7cf0!|_\B!|_2r!|_L3K!#B,$!|\]B!|\@sO4S7tO5!y,$!#?H%Y!#F\&EO2S7uO3S7v!x|'!sP$mO4!%;V&!vy$jQ7jO2S7wf2g024]Q7wO1O;g026C!#4a-2\Q7mQ2]g0281Q7pQ!v|-!#D$'f0O3Q!ta,!tH-O1i2d1v!tG$dg028!t$&Q7mQ7^!xd'f!%Aw$2]Q6!%^{$dO6!#?_%7!s+$!#P4D!wfD7@!|h3s!|h&!|F;!#O1%E!#7MB!~SD!#A7%!~C$x!~>6S7y!tW>!#5u<!#tKH!s;/!#o4$S7z!#5x-{!#632!s$3S7|!#6C&|!#5p$}g02:AS7~g02:m!#6C6{!#n[32!#n{-!tP$!sF&13!#oh$8!$L;&5xO1S81O1S82Q6?Q80Q82!tG$83O4S84!#6x%!vU&2QQ1;g02;_S8!#KH$xQ5}O3S86!#643!vW/IQ63O1S87!ud288O2S89!sb:!s%$!sZ%S8:O1S8!#s$'S8<O2S8=!$Kb18>!#gD<!#7;+}O2S8?!#7;17iO2Q8?!#7;3}!#7;@!v@$O4O2S8@!#7;/}O1Q8@!#7;$<LS8!~#$!~m%!|^S!#Ht%!#R'&KO2O2S8B!|s:f0!#d{:!|r$4!x3%Q86!#8h&iQ7LQ80Q1:Q8!$&Z$!s?,uO3!w%-101Q8>g02>3S8C!si$hQ88Q8<Q6E!yR$3!#aw%88O2!s1'<O2O9O4Q6nQ86!tL$]Q2Qf0O2S8D!w0&!yd%8B!yd$!%SG$Q!sA0!uz2rO2O2!sS,!#]qpEO!#]q3!wcK!$B\$!sg&S8E!#:9^EO!#^YC!x9$f1Q89Q!{r3!#6g:i2e3HnlpB112e!%UX%!w':o!w'+S8FQ2RO!xL'1LO!$KO&1L!$--&!|d$GO3S8HdS8IQ8H!#9N%8!#M}$!#pY$2?^S8J!sZ&!t>15UO2S8!{D&L!y6%M!tE$!#8k$f1Q1L!$36'QQ!sm+!w,$1LO2S8N!tu%!%#g$8L!tG+Q8Jf0!sJ&O!sz/0Q8Kg02@;S8P!s1%AkS8QQ8K!#m%2H!#3~$R!#m%&FO2S8S!#m%1H!#m%/8SO3S8T!#m%J8R!#m%4!tD&U!#m%VHO1Q8U!#m%AH!u,+!#m%&H!#m%'8SQ8S!}}'SO2O<fDO4Q8TQ3@fI!#m%-I!#m%I!$xi24!$DR|!$xQ+8V!$P4F!$Ww/!#Tk@!swHg02COS8WQ!#nZ+aO2S8XQ1:O3S8Y!t=+S8Z!#TWBQ11Q5EQ1@Q5_Q1Df1!%xO'!#Sp+f0!#451NO2S8[O2fE!$>sT!}<%\!|{/8K!|O&]!~j&!#V''!|p'!$zw$8^!sF&<Q!%15'8_!#Jk%8`Q1Z!sX,!%hV$8a!sX$S8b!#w<%8b!sd&3f2O3S8c!$dG&2D2!t4%f1n20!#5G&12!s-%!{e%!%];&8d!tq&8`!v?$M!s+$2S8e!vH4H!ue%fQ1L!t}%g!~4&!s9$O3S8hp,2FDfI!#8>7IO2S8iO2S8jO2S8k!#3A2K!}{%l!#3A&!sV$m!#3A1K!#3A0mO3S8n!#3AKl!#3A4!tD&o!#3AVKO1Q8o!#3AAK!u,+!#3A&K!#3A+mQ8m!#3A&mO2O<fGO4Q8nQ3@fL!#3A-L!#yDL!$I#=!#3DO8VQ5TO7S8p!~H+8p!#^jH!tY'@Q!$m+%!%[\&!}P+!#^C$S8q!#^D4f0!xm$QfN!#xXT!#:r&!$MO$!$GW=!%>j'JO2S8rO1S8s!$GA%S8t!%;[%0!%@>-!tc$!sT$u!$Gl'S8v!$I,/=!#<j-!tI>8i!$O621L!t:,8m!$Hu2!su9!tv'Q1LQ!tW%S8wO3g02DR!uv&11O1g02EL!s0'F<S8!%8{%1Q8x!v29K!$PI,!tn6!v&&KO2S8y!ty0S8z!t4$GfS8{!u%'Q11i2f1s!xL$fS8|g02HSS8}!sG-!uX-O1S8~!u2'O4S90g02I:S91Q8|Q!s4$J0S92!sd2!uV&JgS93!sa&O3Q!ub&Q8zf0O7Q8yQ8yg02KVS94!va$yO2O9i2g5lemm!&As$gf0!$OX+5`!w0%O!%Lu-95!tC+f0Q8y!#n//0g02LBS96Q8!%1`$S97!~{$!#4t,0!#4t0!sg'2Q4r!sN/Q97O1S98!tI/9Q8u!#5j,g02LYS9:!$iV%8rO2S9;!%m%$9<!s_/=!s_&!#6%H99Q9=Q3c!sS'!s%-2Z!#5k:!s1,!sJ$!s%$]Q11g02M!%DW$!s1$Y!#i}$0O2!#[J'!#:+%Q98Q9<!#7/Q97Q9<!%4z7g02N=S9>!sh'=Q9:g02N]S9?Q8sQ9;!$n{I8rQ8r!#7N&r!$n{0BO!w,+!s-+4vOBQ8uQ8u!s['uO2S9@O<!#;;2L!{W$9A!xD1!#8@%!y:/uO3S9B!x,LA!#;04!t9&C!#;0VLO1Q9C!#;0AL!u,+!#;0&L!#;0+!v'$9@O<fHO4Q9BQ3@fM!#;$-M!#;$,!%p=-MO2S9D!$ra1!s7$!vL%!{_%9DO2S9EQ9D!$rl,9D!$rl-9E!$rl28[O!%iL$2O@f0!|C&F!t7+!s9&!se':!sI+Gf0!t4-!%pc$!sL'GQ2d!t3%S9HQ9:f!%wF%9I!v2$!%9UR!$h443!%8m-!%p593z!~R%J!%:5HzO3S9KO!%l|0!%n{:}Q!sQ%!%n{A|O3S9L!tz=9L!sY4}O3S9M!%p_$9N!tW;|!uJ-!sP$O!u%F!ut6{!uf@!%pI-9NO3S9PO!%p68!sm+2!%=35!%=9%8f4!%Hd+f2!s2-!sI+!%pb%3Q46O4O4!%=Op!%;wI!%<x$7O2S9!#OM-!#}2V~Q4?Q!sl+!tLG!%:a'!%oPt4@!tOA9Q!%o5J!sl?3I!%+XM!tA%!%oDr4=!#T|&9R!su`!$D+%=!%=]$9S!%o#P!$'z;4A!u]b4~!%lO/!%$nH58!u50S9T!%l]R!s+$!%$p4!%l=/!s+$R!%kZL0f5!#9;+f3f5!#9:&f0f3!#:E&!sX$8Q!%k2%Q1AQ4!%8P%!%k-%4PQ4RQ!%?q$<!sh+8f6!#?4'5=Q1>f7f8!$G`%!%&5@!%&;H!%j<5!%&A$V!$g%$!%iM,kfVO2S9U!s;$f7Q2d!%iZ&XO1Q2d!sY%!%&B%:f;fS!$vm%?!#Ob,!%&>4W!s+$X!s+$Y!s+$!%@6?[Q!#I<%g02ObS9V!s6$!#OX&!$6Y%1Q95Q8uO3eQ8xQ8wO1g02PDQ8tQ8vfFO3O6O2i2h3SP!%id$h!$0k%e!s+$K!s2-!s8+012eQ!#Zg%FQ6^O3Q!#ft9Q8M!sF$!sZ$!#fE4N!sc%!#f25O!s]/0Q8KQ!#]$-]!s^%!zC&!#\u'^!s=&FQ8_!$$R'9WQ1FQ1ZO!t&+a!sM$S9X!#\a%9X!sY$c!sY'g02RE!#\ZC!&;E&9!#F;&9W!yK$4!s+$3S9ZQ8g!t#$hO1!$3KnIO2S9[O2S9\!#nhJ8k!#nL'S9]O4S9^!#nRS!tE$_!#nUB8=!#|LM!$lJ=!#xO$!#y%/!#I`$!$3C49!$3C&9!$3C$9bg02RfS9c!$l6%!$kc%4!$kc%S9d!#{i+9`!#|1/!sA+!#{Q$!$Oe&!#Lp%!$Oj%!$|3+S9eO4S9f!$3k/!vzUQ2ZfI!s~-2S9g!$,q<9hO4S9i!$3v9!#{o+O2S9j!#{[E9bO2S9!$3p28=O2Q9!$3p39!$3pA!v&$O4O2S9!$3p/!s^$9l!su$!$b{%!#{Y8!{pOJO2S9m!#wWZ8r!#wR$!|#+n!#wPI6l!wa<o!{m&!w?;!#Up%!$bp&9_Q!$K5'9eO3O3S9pQ9gg02SRS9qQ1;Q9p!y;+!#uK%!}<$!yD-!sW%T0S9rQ9_Q6~!sr$Q5q!yk06O5Q6n!#476!yb&!u&9!}qCI!}n6!s>6I!s%7c!}x's!~',t!~8/uO!~K4v!s95w!~^'w!}J%xQ!~Y/!$vi'1HQ!sd$!~L,!sA0u!sA-!~C$9tO1S9y!~T&9y!t'%zO4S9{!$?<5!zwD2ZQ9[!$bD+O2S9|!zx09]!z?%!~?%}!$oB<8:O1S9~!ux+:0O2S:1!~JGxO2S:2!~J29jO2Q:2!~J4x!~JB{!~J':3!~J0xO1Q:3!~JZ6l!$=d&:!v4%n!$%wTQ2Zf!%5e-2S:5!#6O<:6!}l&!va;!}l3\!}l-z!}l$:7Q9|Q!}g%:7!}g4\O2!xg/!sR$rQ9\!yo$z!}b$!y21!}c>}!ty>!$9|BI!}i:!#=$7!s2$!}Q%S:!%yj$:9!}--::!}A3!s$3S:;!}Q&:;!|L$:<Q7~g02UZ!#=-,IQ16O1!$9n-!t$$!#='51HQ!tP$!sA&8!%_>-IQ!tr%!tF%=!$:0%:=!tF%>O4S:?!}l&!|i'!$:0%VLS:@!$/,%5zQ9gO3O1S:AQ6!$:84IQ!},/BO2S:C!$9?1:D!}>F:<O2S:E!}>2:1O2Q:E!}>3:<!}>A!uO$!}>%F!}>/!s^$:FO3dQ!$9:=!#4fGm!z}/!#4c0!}U&!|S'!$9:I:A!$8y%:1!$9:+:>O!$9:+:1!$9:6:DQ8CQ:AQ:0Q65Q:B!$95%:>!#ew%65O!$95&:B!$95+:AQ2QQ!$9''!x_/:5O3!&v1&Q!sF6!#3X'L!#3X0G!s]+!$9:e2Z!#@g-M!#360!#@nX9D!#@n/!#6DX!%Cb,S:HO2S:I!$9PJ66Q!|'3!$9P<i4HendpB112i!$9Q'!wL8K!wL/!}a%J!$7a-!$9J%zO2S:K!#P`+:@!$7o$!sE%:IO2S:LO2O1S:!$8x/0p,1lQ8P!s,%Q!s,$!#oE1N!~\%!#y&'LO2S:O!#oP1N!#oP/:OO3S:P!#oPJ:N!#oP4!tD&Q!#oPVNO1Q:Q!#oPAN!u,+!#oP&N!w'$<O<Q:OQ:O!|e'OO2O<fJO4Q:PQ3@fO!#oX-OO!$7uz!$7-D!$60$8XQ13Q1dO1O3S:R!#`nJ!#d4?H!$8e/!$+i+Z!#_SD!ud$Df0Q1iO!&I$/1!#^=%CQ1Df2!$7<2!$7B,!$c~$3LH!&Ff$!$+oT!#4^$S!#Y6'!{r$!{@$!{t&G!|Z$1S:T!|X/:!#Z/,!sY+f0!sP%U!$AA0:HQ8P!s+$QQ:H!|@3O!zz%V!|@'MO2S:W!|@2O!|@1WO3S:X!|@LV!|@5!tD&Y!|@WOO1Q:Y!|@BO!u,+!|@'O!|@,WQ:!'Gs&:!'Gs$KO4Q:XQ3@fP!|@/P!|@E!#eQ0!#rp1!#uT31y!#sK$:ZO!&cN4!#r01!#qY&!s632Q4{O!#qiE!#kYa!#kK%!&,0'<!%0B,!#kVW8VQ2NO!%`fdLQ!#3@5!$E#[58!#km&:[!#lEDLQ!$Ch,!#l@Y;!yI1C!|x+f!%Zd,S:\Q1>!$B$$O!%aM$C!#ky$Df4!#4^%!%k&'Zf4!s`/]!sM$Q:]!#4g8!#k?B;!#jy$U!#jy&=fWO1!~z$Uf6f7fR!#5G$O8!#5BX^!#5B5:H!#4h$_!#5:$5A!sH42ZfN!#Cj0`O1S:a!$Ek'2Q!sQ-O!sQ1b!#i$%1000!t$'`!#h8$:c!t9,:bO1S:d!#6<%!#h=%VjQ:`O1f0O4Q:cQ9YQ9Z!#?p%2ZfP!w>/ef1O3S:fQ1F!xB%!uR%eO3S:gO1!%?t+!%?l$!#E'+Q2ZfQ!u%1h!#EM1Q!#EM-S:iQ!%@+4S!#6R$j!#7p&QO2S:k!#7p1S!#7p0kO3S:l!#7pKj!#7p4!tD&m!#7pVSO1Q:m!#7pAS!u,+!#7p&S!#7p+kQ:k!#7p&kO2O<fOO4Q:lQ3@fT!#7p-T!#A2d!#3R?BQ11Q6xQ58!%gd-!s=+4<O3S:nQ6x!%?`I!wS+!y=/3;!%?T$!y--0!#KU/!%?P%f0fY!&UY%!%?<V!#IF$:hO2Q1;e!s5'i!s5%S:o!%?<'!#ft2Q2ZfR!{x/pO2!s\$!#NEE:!$_yVSO2S:qO2S:rO2S:s!#MhaS!u2/tO2S:u!#Mh=S:vp,1FQ!%^^&!$oe9`fSQ:p!u58RO2S:w!vB%!~&1T!|d%x!~&'!sP$y!~&2T!~&1yO3S:z!~&Lx!~&5!tD&{!~&WTO1Q:{!~&BT!u,+!~&'T!~&,yQ:y!~&'y!~&$PO4Q:zQ3@fU!~&/U!uf$!tj+20!%1VM9T!$'JH!&Iy/D!~,'!&I|%:|!}|+!%0ZY!x4$3;!'6M$!#t~$!s:$f1!&o%$:\O!$%t-!%0@4U!#R\$=fWO1f2!%0C/!%s#'!t9%!$SeRg02WKS:}!#B/UDQ2A!#B/+O!&1gC!$TX,!#CG9!#BrH!&I#+!%}/K!wO/f1Q3;O3Q4!'o<%Q8q!#B;/!$Ma-:~!#B;%~f3O!%},=!$Uk%Sf2fP!wd'!$MD&0Q1NQ:wO1S;0!$QV+Q:pO2S;1O1S;2O3S;!~K'!$D&$:wO2S;4!s4&;1O2S;5O3!'>C?3_Q;0Q;4!$JTI:wQ:w!}8'wO2O<Q;2Q;5!seJ;1Q;!~8';!~4'!$G@$;1!$G61!s7$!uU%;5Q;1!$Eu,;1!$G'-;5!$G'2!vL'tO2S;6!~g%!$HN-TO2S;7O2S;8!tA1!&Yn2!sK%9Q;!&Yn-;!&Yn/;9!tL+S;:!'9f/UO2S;;O2S;<Q!~6,!s%%!$E:944O3Q:Z!#O^%S;=!sP&5\!s/&;=Q5]!$B|=!&Y1$!$Bj,4{O!$BXq!#MHB2L!&d:0~Q!'Qa+;!'3'&!#6YF;!'3Xa;>!$@L051!$Bft!v'L4~Q:|O3S;?!uxH!#6#$!sS+!ux[?!&HxND!$CF<4J!$?>VQ!{Y/!|w/1>Q1>!#R&-f!|M$!%&#%11f0Q;@!}%/@!}%%59O2!#3,11>f4Q:\O2S;A!se+2Q;A!se/A!}h-f2!#35+!s7&f3!$?,3!$>m7!#7X%Wf3f1f2f4!'Vl&i2j2z!#Gs$ji2k2H!s2%ki2l2z!&@D$li2m2H!s2%mO4Q;!'Pt&1NQ:qO1S;B!s4$F!&UQ$!$b{'!&UZ'O3O!'qr$!u+$!$e`;;B!$fF&;C!$cn%:r!$cn3S!&5_/S;DO3S;!}V$Fg02WoS;!$Tn%i2n1A!us$nQ8}!s:%g02X^S;HQ;HO4S;IQ1Fg02Y7S;J!sJ+Q;Hg02Yi!$Dj'g02ZGS;KO4S;LO4S;MQ2Gg02Ze!sW+!sZ%[X!s4%O2!s9$Lg02\E!s9%!sP'K!$kC$!v+$!$<v%g02\gO4O8S;N!v`2Q1NQ;7O1S;O!v9+PO3!sL3;O!vf1!sS,Q!vf&!#Hg&!#8c$R!vs4T!vs2SO3S;TO3S;UO3g02]]S;V!so$!x'&-!z#%FS;W!#<~'!$gi+p-0Q8~!w'&X!t}%O1Q8{!tm$!'__%S;YQ8}!s8%!sj+;XO4S;ZQ91Q;YQ;ZQ92!sH&;XQ!$h4+!wm+^XO4O4!v1'O1O4S;[Q1LQ!$gw$1LO2S;\Q;PQ;UQ;VQ10!$hw'!sq'!u>&]!#?I'!$j%,!s-'8~Q8~O4S;^!vY%!uC&0Q;!'+m%S;_!uC$0Q!so-;^O4S;`!uC$_Q;`!uC$!sH$;^!uC-!t4/9!'_+%O!uB$!uP%!t?%O4Q;O!uM$0Q;O!''C&;Tf0O;O;O!#4k$gfGQ!'+{,!y+%!y;&BQ;CO3S;a!s7&3WQ;B!$HZ%;CO2S;bO2Q;D!#=6'1O1!~3/f0!}~+F!t3/!&:Q%!st$;BO!&:?&!~+-c!sw9!tm%!$r5'3WQ;O!t^'QO2O2Q!zF%d!#3H,FS;e!$lF$Q1U!#3|2!{k-f0Q!|8$!sc02!u,/!'^v%Q!sv+96!v-$bO2!s~9!sW'!t|-f0!ts&!t30!#G-+U!v5&9>!t%'S;fO2S;gO3S;h!#Be%1B!#BY+!#G4%qO2S;iQ9:Q;i!$c7$;j!#C,$k!#G;D!'[9&Q;gQ;k!&yM8!'\v0Q3e!x+$i!#GqJqQ:q!#Gq&qO2O<S;lQ;fQ;j!t=9!$lc0Q9?!t=&;l!$l$-BO<!#]Z%;8Q;:Q!#ER$9FQ9HQ!$f/$!#G0&f2f0O2S;m!#HG2m!#G+2mO2S;nQ;m!#<B-m!#G+/n!#HR4f3!'XG'!#8U'!$g6J1{O3S;o!#G+%p!#F{&p!$eI6{!#GT'q!sN'q!sN,9P!sC&r!sb6!$e?'S;s!sb'!s/+!sW4!$e~+!#qk-zO!$eI+S;t!sd't!t=4JQ;oO!$fVA9MQ4y!#rV5!s$9!}>$!#Ix88!$e_-6f3!#J2+!#J,~!#J,?4;Q4DO3S;u!#IzNu!#G$+52O!$dt~!$dt54DQ2AQ4;!#HT`2DQ4?!sl,!tAG!#WU-!ujs!'WoB;Q2AQ!'$AFBQ4H!$fdG!sf955!tWB~!&X`1!t6C!&f[J2@Q!&ZX-S;v!$di{B012S!#5TA!#6z-4Q!#Lq,4QO3O2Q5:!$de,!sB%6!$e?/2!$e?,6f2!$e?/!'QA,>!#MB$!#N2+5O2!sl&f;!$eS&1@Q4PQ1D!t1$2O2Q5!&U]&1Bf5!$eDE!$e>U!s+$S!'9P%>Q2kf[O2S;wQ!&hT,;w!s1$f5!$z^%AQ1>f5f!u5$BO2f3f5f[!#vq$d!#N[$f6fX!$eN0i2o2z!%@_$oi2p2H!s2%!+AB$j!#Nq$!#Nk$!#Ne$!s+$JO4Q;h!#Nk&U!#@eEf0!#JO2;O2S;x!#JO3U!#JO,S;yO3S;z!#A=1!t6+!#CL${!xD$!#<`$xQ1L!#L5-;yO3Q4!ve$<!tL/!$hv$LO3!z<&!#j&,!$6ueA!%Ey&LO2!|^+|!}`C!#ga9;|!#g7-!'6X83!'Ln%!}^E!$%{'!|]&1L!#ja-L!#fL,f!#UT:;f0Q4S!#qI1XO2O2f1f?!#jq+!&yX+!#Q13!xZ&V!#P'/fS!'MW$!&oX-1!$A`%!&oU$0000S;}!sI$mQ1FQ;{O1e!#GxC1U!#Gq,e!#J,%9>Q;OQ2b!u-$!&'`+;bQ!$mK$!#K+'O6!'UR'Q;cO3g02_H!sH$!&[p$3d!#Kf&g02_eQ;BO1O6Q;ag02`J!sq%!st+4O6!#ML,E!st$a0!s6'CQ;DO4O6O2Q1NQ;6!+&~$!th%O5!$G=7RO!$G=/S;~!sY,!s+$i!s24!s++012iQ!$'L%J!$n5-!$DS/!$nl/!$'G$!$;~-T!s_0!$;e-U!$nn0:HQ!$-B-_!s^%!$-1+!$nA$!s4'b!$+|,!s:'`!%LF$<!s7+d!$,v,g02aN!$,I+<0Q8dQ8eQ:fQ:g!$+q<p!&\y$<1Q!$+J%1Q!~m1!%G=E!~mE!#u]%!'lV%<!~s'!#=0H:n!$%O52DO3!$%L-!#qtU0Q2Z!'LU-!#{l'!yu-1!$%o$6y!$%c1!#ql3fR!~0$!$Bh'!$%K1<1O2S<3Q1;eQ!$%?,!s8$!$$s9!#~d%:C!#~d@!xI2!#rp%Q6qf1!tR+5z!$&o-pO2!&C&/!sD$!$Qg`<3!$QFP;RO!$Q<2!$jF'!ugCp,2NFQ:sQ2a!#Z,2!#5L$!#<'&<4!#W9+!xF$8x!#75$!&=]&c!$z;&x!sa'O!y5$5!yD%EQ1_Q8xQ<4O1g02b0!t/0Q;FQ!#d?&!xs$nQ;IQ1FQ;JQ;MQ2GQ!#bS,!ta&!#=-,TO3Q!#a/$!#`2/!#``'!#_R$;\!#\{/!#\y+!#XX-;BO3S<!'CI%Q1BQ;i!#WqN!#V,%!#vr':q!#UQ1!s7$!#?F%iQ:q!#UF,:q!#UF/i!#UF+;9!#U8'!}''!#u7=0O3!#Ta+!$Eo5!$&~D!#QUz}Q2D!$69,NO!'}YR6O6!#sjI!tcAEQ2AQ!#684!#Km$!$D8SB!+He4!#qC34L!#ZI$!#Gv$@f4!#px&!#6=$3Q:~!#61+Bf2!#p=G!+I:,AQ9U!#q9-1Q9UO3!#AO$f1f2f5O7!#B&&!#HN+O4Q<5!#HHA!#c/%!}+'!#Gg%!#Ge3!%U&/!&y|'!#Aa$S<6Q!#BH-<6O1S<7eQ<7e!#b~$!#?~&2O3O6!sc$g02d4!'$G,6O2Q:u!#B;-!#@'Qn0112`!'k'$01!'j}'!sJ%`ODOD!'u1%!%0gA!sn:e!sn'Q5lQ2\Q7fO2g02dRQ7ef8!&w5$!#8d47jO4eODi2q3sfA!si$qi2r4sf!'u>%ri2s3sfE!s3$s!#C<+5cQ!&`{$!v[-!u5%s!s+$h!u;-hi2t2CR!s2$ti2u4BYT'!s4$ui2v2R!s^%vi2w2BS!s2$w!s+%Q1S!'o$$A!s+$B!s+$!+ei/i2x2I!+N4$!+wB$2f0!#9R%2o").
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


(* [comment removed for export] *)
Lemma ashsafe_stdout : forall wpos l, 0x67bec8 <= wpos -> 0 <= l -> ashsafe [(0xd4530 + 40, 0xd4530 + 48); (wpos, wpos + l)].
Proof. intros wpos l H1 H2. unfold ashsafe; cbn [disjoint_from]. repeat split; lia. Qed.
Lemma appW_stdout : forall wpos l, wpos + l <= 0x67c2c8 -> appW [(0xd4530 + 40, 0xd4530 + 48); (wpos, wpos + l)].
Proof. intros wpos l H. apply appW_cons; [left; cbn; unfold KLOW; lia|]. apply appW_cons; [left; cbn; unfold KLOW; lia|]. apply appW_nil. Qed.
Lemma RBstdout_facts : r_lo RBstdout = 0x67bec8 /\ r_hi RBstdout = 0x67c2c8 /\ r_rlo RBstdout = 0x67bec0 /\ r_rhi RBstdout = 0x67c300.   (* [comment removed for export] *)
Proof. repeat split; reflexivity. Qed.

Theorem fwritex_stdout_proof : fwritex_stdout_stmt.
Proof.
  unfold fwritex_stdout_stmt, out_stmt. intros St get_so set_so GS SS. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3.
  intros KH ENV RS1 IN1 RB1 INB RSTK RIMG RSRC RFP RBUF RSH1 RSH2 S47.
  (* [comment removed for export] *)
  pose proof (rclean_shclean _ _ RS1) as SH1. pose proof (rclean_lt _ _ RS1) as LT1. unfold inreg in IN1. destruct IN1 as [IN1a IN1b].
  pose proof (rclean_shclean _ _ RB1) as SH2. pose proof RBstdout_facts as (ER1 & ER2 & ER3 & ER4).
  rewrite ER1, ER2, ER3, ER4 in SH2. unfold rrng in RSH1, RSH2. rewrite ER3, ER4 in RSH2. clear INB.
  destruct SINK as (ACT & flags & mode & tail & bufbytes & FC & FL104 & BUF & BUFP & BUFL).
  unfold OUT_DEPTH, GLOBALS_TOP, STDOUT_BUFSIZ in *.
  change asegs with asegs in *.
  pose proof SSP as SSP0.
  destruct SSP as [GOT GUARD]. change asegs with asegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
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
  unfold stdout_fwritex, stdout_towrite.
  apply (implAM_updso get_so set_so). rewrite <- ESO, ACT.
  apply (implAM_rdso get_so). rewrite GS.
  set (st1 := set_so so st).
  assert (ESO1 : get_so st1 = so) by (unfold st1; apply GS).
  change (so_buf so) with buf. unfold STDOUT_BUFSIZ. cbv beta. unfold zlength.
  destruct (1024 - Z.of_nat (length buf) <? Z.of_nat (length bs)) eqn:CMP.
  - (* [comment removed for export] *)
    pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'.
    eapply implAM_evt.
    { eapply (fwx_nofit RNG) with (lo := lo); [exact FC | exact EA0 | reflexivity | reflexivity | lia | lia | lia | lia
        | destruct (so_first so); lia | destruct (so_first so); reflexivity | exact ST | lia | lia | exact MI | lia | exact RSTK | exact RFP]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    transport_after_call asegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then 796748 else 793640) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    eapply implAM_mono.
    { eapply (stdout_writefn_spec get_so set_so GS SS RNG) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | rewrite <- zb_to_bytes; exact SRC
        | reflexivity | reflexivity | reflexivity
        | exact ST1 | unfold STDOUT_WRITE_DEPTH; lia | unfold GLOBALS_TOP in *; lia
        | split; [exact GOT | exact GUARD] | exact MI1
        | lia | unfold zlength; lia
        | right; unfold zlength; split; lia
        | solve_rng | exact RSRC | exact RIMG
        | exact SPHI | clear - S47 LSB; unfold zlength in *; lia ]. }   (* [comment removed for export] *)
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESO1 in FC2 |- *.
    pose proof (rw_cells_transport asegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport asegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
    unfold out_post, SR. do 16 eexists. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
    split.
    { (* [comment removed for export] *)
      unfold SINK_stdout. rewrite GS. split; [reflexivity|].
      exists flags, mode, tail, bufbytes.
      split; [unfold stdout_cells, wfn_of, lbf_of in FC2; cbn [so_after so_buf so_first so_lbf_nl] in FC2; exact FC2|].
      split; [exact FL104|]. split; [exact BUF2|]. split; [reflexivity|]. unfold zlength; cbn; lia. }
    split; [exact SSP2 | exact SRC2].
  - pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'.
    (* [comment removed for export] *)
    pose proof BUF as BUF0.
    apply (rw_cells_split_CB asegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
    cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite firstn_all2 in BUFb by (rewrite length_skipn; lia).
    destruct (so_lbf_nl so) eqn:LBF.
    2: { (* [comment removed for export] *)
      apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      eapply evtF_mono.
      { eapply (fwx_fit_plain RNG ra sp gp tp t0 t1 t2 s0 s1 a0) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
          (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn (length buf) bufbytes) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x67bec8) (SHI2 := 0x67c2c8) (RLO2 := 0x67bec0) (RHI2 := 0x67c300);
          [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity | try lia .. ];
          first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
        | apply ashsafe_stdout; lia | apply appW_stdout; lia | solve_rng | lia ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      assert (GOT2 : rw_cells asegs m2 854760 [C8 (Z_to_bv 64 6797304)]).
      { eapply (rw_cells_transport asegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells asegs m2 6797304 [C8 canary]).
      { eapply (rw_cells_transport asegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport asegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      { (* [comment removed for export] *)
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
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
    2: { (* [comment removed for export] *)
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      apply implAM_retb. apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
      pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48); (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
      pose proof (wmono_refl asegs m) as WM.
      rewrite EA0.
      carve_frame 64%nat ST.
      do 13 step.
      if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
      do 3 step.
      if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
      do 3 step.
      if_cases Hl; zify_cond Hl.
      1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
      step. if_cases Hz; zify_cond Hz.
      1:{ (* [comment removed for export] *)
        eapply evtF_mono.
        { eapply (fwx_tail RNG) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x67bec8) (SHI2 := 0x67c2c8) (RLO2 := 0x67bec0) (RHI2 := 0x67c300);
            [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
            | clear - LO GLO; lia | clear - SPHI; lia | exact MU | exact WM | exact MI
            | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI KH IN1a IN1b LT1; lia) .. ];
          first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
        | apply ashsafe_stdout; lia | apply appW_stdout; lia | solve_rng | lia ]. }
        cbv beta. intros ms' PO.
        destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
        unfold out_post, SR. do 16 eexists.
        split. { reflexivity. }
        split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
        split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
        destruct SSP0 as [GOTm GUARDm]. change asegs with asegs in GOTm, GUARDm. unfold got_ssp, ssp_guard in GOTm, GUARDm.
        assert (GOT2 : rw_cells asegs m2 854760 [C8 (Z_to_bv 64 6797304)]).
        { eapply (rw_cells_transport asegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (GUARD2 : rw_cells asegs m2 6797304 [C8 canary]).
        { eapply (rw_cells_transport asegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { unfold boxed in BUFam. eapply (rw_cells_transport asegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        { (* [comment removed for export] *)
          unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
          exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
          split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
          split; [exact FL104|].
          split.
          { assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
            { cbn [app]. apply (proj2 (rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
              cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
            apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
            rewrite LSB in J |- *.
            replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
          split.
          { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
            rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
          change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ Hz. lia. }
        split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
      (* [comment removed for export] *)
      do 4 step.
      replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
      eapply (scan_loop RNG _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | first [exact RSRC | unfold zlength in *; exact RSRC | solve_rng] | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      2:{ intros k a3x Hk Hanl. exfalso. clear - Hk Hanl CI'. lia. }
      cbv beta. intros a3x _.
      step. step.
      eapply evtF_mono.
      { eapply (fwx_tail RNG) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x67bec8) (SHI2 := 0x67c2c8) (RLO2 := 0x67bec0) (RHI2 := 0x67c300);
          [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
          | clear - LO GLO; lia | clear - SPHI; lia | exact MU | exact WM | exact MI
          | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI KH IN1a IN1b LT1; lia) .. ];
        first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
        | apply ashsafe_stdout; lia | apply appW_stdout; lia | solve_rng | lia ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      destruct SSP0 as [GOTm GUARDm]. change asegs with asegs in GOTm, GUARDm. unfold got_ssp, ssp_guard in GOTm, GUARDm.
      assert (GOT2 : rw_cells asegs m2 854760 [C8 (Z_to_bv 64 6797304)]).
      { eapply (rw_cells_transport asegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells asegs m2 6797304 [C8 canary]).
      { eapply (rw_cells_transport asegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { unfold boxed in BUFam. eapply (rw_cells_transport asegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      { (* [comment removed for export] *)
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
    (* [comment removed for export] *)
    pose proof (proj1 (Z.ltb_lt _ _) CI) as CI'.
    set (i := after_last_nl bs) in *.
    eapply implAM_evt with (P := fun ms1 => exists (k : Z) (a3x : word) (j8 : list byte) (m1 : mem),
        0 <= k < Z.of_nat (length bs) /\ i = Z.of_nat (length bs) - k /\
        ms1 = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf)))
                (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3x a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + Z.of_nat (length bs)))
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xc26f0) fc None m1 (seg_rom asegs) /\
        rw_cells asegs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\
        munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\
        stk asegs m1 lo (bv_unsigned sp + -64)).
    { pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
      pose proof (wmono_refl asegs m) as WM.
      rewrite EA0.
      carve_frame 64%nat ST.
      do 13 step.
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
      eapply (scan_loop RNG _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | first [exact RSRC | unfold zlength in *; exact RSRC | solve_rng] | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      1:{ intros a3x Hanl. exfalso. clear - Hanl CI'. subst i. lia. }
      cbv beta. intros k a3x Hk Hanl.
      apply evtF_done. exists k, a3x. eexists. exists m0.
      split; [exact Hk|]. split; [subst i; exact Hanl|]. split; [reflexivity|].
      split; [exact FR|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. exact ST. }
    intros ms1 (k & a3x & j8 & m1 & Hk & Hik & -> & FR1 & MU1 & WM1 & MI1 & ST1).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    transport_after_call asegs m m1 MU1 WM1.
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    do 5 step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
    { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
    rewrite <- LFI.
    rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
    replace (Z_to_bv 64 (if so_first so then 796748 else 793640) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at asegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
    { rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in SRC. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) SRC)). }
    apply evtF_done.
    eapply implAM_bind.
    { eapply (stdout_writefn_spec get_so set_so GS SS RNG) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1, LBF; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | exact SRCa
        | reflexivity | reflexivity | reflexivity
        | rewrite ESP; exact ST1 | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | unfold GLOBALS_TOP in *; exact GLO
        | split; [exact GOT | exact GUARD] | exact MI1
        | cbn in RA0; clear - RA0; lia | clear - LFI BS Hk; lia
        | right; rewrite ESP; clear - LFI Hk SEPS1 SEPS2; split; lia
        | rewrite ESP; solve_rng
        | eapply rng_sub; [exact RSRC| clear - BS; lia| rewrite ?LFI; unfold zlength; rewrite ?length_firstn; clear - Hk Hik IR BS; lia]
        | exact RIMG
        | rewrite ESP; clear - SPHI RSP; lia | clear - LFI BS Hk S47; unfold zlength in *; lia ]. }   (* [comment removed for export] *)
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESP in MU2, ST2. rewrite ESO1 in FC2 |- *.
    apply implAM_upd. cbv beta. rewrite GS. unfold st1. rewrite !SS. cbn [so_active so_buf so_lbf_nl so_first so_after].
    assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport asegs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
    assert (BUF2 : rw_cells asegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport asegs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
    assert (SRC2 : bytes_at asegs m2 S (zb bs)).
    { eapply (bytes_at_transport asegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    rewrite (ret_pc_even 796424) by (cbn; lia).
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
    (* [comment removed for export] *)
    assert (HS2e : S2 = S + Z.of_nat (length bs) - k).
    { destruct HS2c as [E|(_ & _ & E)]; [exact E|]. exfalso.
      pose proof (shclean_app_blk _ _ _ _ _ SH1) as AB. unfold app_blk, KLOW, KHIGH, KEND in AB. clear - AB E IN1a IN1b. lia. }
    (* [comment removed for export] *)
    xport_env ENV MU1 WM1 as ENV1. xport_env ENV1 MU2 WM2 as ENV2.
    xport_reg RS1 MU1 WM1 as RS1a. xport_reg RS1a MU2 WM2 as RS1b. pose proof (rclean_shclean _ _ RS1b) as SH1b.
    xport_reg RB1 MU1 WM1 as RB1a. xport_reg RB1a MU2 WM2 as RB1b. pose proof (rclean_shclean _ _ RB1b) as SH2b. rewrite ER1, ER2, ER3, ER4 in SH2b.
    eapply evtF_mono.
    { eapply (fwx_tail RNG) with (lo := lo) (cap := 1024%nat) (src := zb (skipn (Z.to_nat i) bs)) (m0 := m2) (S := S2) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x67bec8) (SHI2 := 0x67c2c8) (RLO2 := 0x67bec0) (RHI2 := 0x67c300);
        [ exact FR2 | exact FC2 | exact BUF2
        | rewrite zb_length, length_skipn; clear - CMP' LZ; lia
        | exact SRCk
        | rewrite zb_length, length_skipn; clear - Hik Hk IR; lia
        | exact ST2
        | clear - LO GLO; lia | clear - SPHI; lia | apply munch_refl | apply wmono_refl | exact MI2
        | try (cbn in RA0; clear - RA0 HS2 HS2c LFI Hik Hk IR LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI KH IN1a IN1b LT1; lia) .. ];
        first [ exact ST2 | exact MI2 | exact KH | exact ENV2 | exact SH1b | exact SH2b | exact RSTK | exact RIMG | exact RFP | exact RBUF | exact RSH1 | exact RSH2
              | apply ashsafe_stdout; lia | apply appW_stdout; lia
              | rewrite HS2e; solve_rng | solve_rng | rewrite HS2e; clear - IN1a IN1b Hk Hik IR BS LT1; lia | lia ]. }
    cbv beta. intros ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 & -> & MU3 & WM3 & MI3 & ST3 & FC3 & DST3 & SRC3).
    unfold out_post, SR. do 16 eexists.
    split. { reflexivity. }
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - apply (munch_trans _ m1 m2 m3).
               + eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia.
               + eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split. { eapply wmono_trans; [exact WM1 | eapply wmono_trans; [exact WM2 | exact WM3]]. }
    split; [exact MI3|]. split; [exact ST3|].
    assert (SRC3f : bytes_at asegs m3 S (zb bs)).
    { eapply (bytes_at_transport asegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. change asegs with asegs in GOT2, GUARD2. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (GOT3 : rw_cells asegs m3 854760 [C8 (Z_to_bv 64 6797304)]).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact GOT2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    assert (GUARD3 : rw_cells asegs m3 6797304 [C8 canary]).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact GUARD2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (6799048 + Z.of_nat (length bs - Z.to_nat i)) with (6799048 + k) by (clear - Hik Hk IR; lia). exact FC3. }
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
End CANSEC2.
