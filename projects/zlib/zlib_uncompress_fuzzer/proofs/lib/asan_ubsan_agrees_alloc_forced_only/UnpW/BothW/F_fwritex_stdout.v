(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fwritex_stdout () := KReplay.lz_vm "#$VHI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u_25Logic2eq00C56Stdlib6ZArith6BinInt1Z6of_nat!sF<3sub!s}83and!s~>2le!ul>Z01!s`>tC!t?8notC4!s[&5Lists4List2In!t8@!vYH1!tA,!t%%7ListDef5skipn!v]=to!v]$99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4LibA5ExecF4evtFC:!t5yUnpW5BothW4BImg5bsegsC<!t;~!t;$@F_fwritex_stdout7CANSEC24Scan7scan_stK!}t@1!y%+9micromega;ZifyClasses7rew_iff!sMB5mkrel!z688iff_refl!siEappK!}9;!{W=>pow_pos_nonneg!}A=pow!}A84True!}B>:pow!t'&!vk<4list02I!uZ5:ZM!ue,!t#$!x{$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!~s@3!t6K2!z=A2!u{N1!wCB1I!sFA!w776VarMap1t!uH8!sD,!xG7!sD,!t$75Tauto8GFormula08I!vPC7!sQ'0C!su;5eK!#<>/!u^3uni!t\?4kind01!t|F4K!t|L1!y`>5PExpr!sI8!st13Op2!spG4!sIE!z0=!v=%!y]=6option!zS8!v?35!sJF3!umI5!x]<8B!sq&!sH6!|4-CZ!sT$Checker_sou!y:?bool!#B1-!sF81!t@A=!t@0!sR6!|&&4find!#=sy3Lib3Mem>bytes_at_bou!t<|6Common<F_fmt_fp_lib2zb!#9c<add!#G?;6length!#;u76eq_indC;!#>|~!#>|?9zb_!to>8!to%_rI!|VC0!|xD!#De;6firstnC!#J:?7Z_to_bv!#DlzSpec6Prelim4znthC3!t\%7tactics<f_equal_help!u@;3map!y<<8ltb_spec!vj<8BoolSpec!#@-=3ltb!tM<nth!s_34Znat5Nat2Z8inj_succ!sJ>9i!#B9'!x~79False!zr$!sE77!vC&!sC23Nat3sub!#KX6<!z<%_!#JY@3max!t@9iff_sym!uI>7inj!#FTE6mkapp2!so+5!sn$8PeanoNa!u:,!t7=;!v~%b_!t{$!t;48ZifyInst@!#PU$_!#L}$_eq!yI=max!yI7!#GP%or!#@vA!#><F6!#:WH3!#<{D!#SY85!yI$!{8-!vw7!#6?4!s=,!yJ59n!yG4!s{67add_0_r!sh7:!#3y$_map!t/8!t'$!sD%ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_bytes!#;[~Mem2wa!t0~3Mem=!#<e'rea!#?U25!w;$2le!#FJ7!|q/;!#Pn%_rev!|V>6inj_le!~1C!yJ5!z/&proj!#J>,!#9c1Forall!tz-!xf-=!sC%_f!s,$!sH76nth_InC!uy9t!uLDt!#>&~!#>&A=split_at_znth!#<7~!#<7%7z!#?A7!#O},app!#CJ~on8PropExec5v!yG%!#?J>;bv_unsigne!#FG~4StepF!t7'_!#@g%_add_r!tE~!tE$D!tE7!#5;:5Riscv3Sem5alu64K!sN@5Instr5aluop01!xE~!xE/7alu!u9$!#b3~!wv$<sf_evtF_step!wm~5Frame3mkR!va~!va0seg_romK!#kbC1!|MAD!yi'obligation_1!yJHinstr0:!vt~6MState2MS!t_A7Prelude4tree02!sSO1!#>jY:fetch_word!#TWA2!t0Z8is_ecall!#V#<prod00I!wsM!#VS=!sr$1!#3[@7DecodeC:d!s-$_any!xl~8!}x$ast8sf_congTK!vhY>machine_result01I!#DNY!sn'state!vk4!#hy-!#6H~!#6H-6v_addi!~AA9bv_!#;f%!|$Izext!syA:bv_extract!#hT=N!|mM6BvBase@le!#HL$_to!|k$!#GJ~Mem3zxb!t1~3MemAzext!vK'!uS$!#>m~Step@!#7y&lit_self!#Qa;!#N++!x[?6!#?WF!yS+sext!{d~!{d/9b_add!t?~!#45/<sf_load_goalK!#KpA2!#@j~!#{w$6acc_in!#A{~!#A{$=rng_acc_litZ'!upC!#>{N6!sRHmsiz!#6Q|!xR0?sf_install!xZ$I!#H3C4core00K!sOJ1!|TI9bvmap_se!{@~!{@,7s!#~>%!ya~!ya%Aeff_fp!|V%intro!vWE3eff!xl|!tj-;sf!{L$conv!{&N5!sRG;branch_cond!xrK6bv_eqb!#B@~!#B@21!#6F~!#6F-!v,&pc!#gc<!uq~Lib7ZBridgeBinr64!#V?'_lit!tD~!tD'6zr_lit!#etD7!v><6eqb_eq!#ZD+7!#`>%9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!$8P$!}7{Spec5Stdio=after_last_nl!uP?@reflexive_proper!sS?:respectfu!sz@I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!w#E<eq_R!sU=!t4,?eq!u_&!t`3!#k=+mi!#q@>in!#feA3inj!#of>7Inj_Z_Z!#m$?!tR6!#g#2!tu?8min_spec!#fe7!#sz%!#yn%!$>#~!#eh8C!z]0_found!#H$<eqb_neq!#9?M8!#j778eq_!}~$!#Gz~!#Gz,8!#`&%i!#:uS2!#gX;4neg!#y>+4Bool!s'$=negb_true_iff!#uME7!|3?Bsubr!|o&!~u4!vp-3iff!sn5>!sn+_Prop@not_iff!#6,6Program6Basics4flip!sD=imp!#3}?F!u+/!#4XH@!sY1f!sS@5flip2!#5O?iff_flip!#8n$!t'-!s\?N!#4g'_partial_app!#9TNiff!#5T-!~P58!#x>%!#y|?8sub_diag!sh7A!#xa$!sn&comm!#y/=app!zb6>!zb$f!$%x$ff!#3~~!#3~9F!#3~0app_non!#u?79!sC$il_l!#34~on:Stdio_pure=!#Aq-8".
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import F_syscalls F_printf_iface F_stdio_write F_fwritex_gen F_stdout_write StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import MonadF RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import Shadow SysStepF.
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
  Hypothesis SRC : bytes_at bsegs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.
  Hypothesis RS : rng RNG S l.     (* [comment removed for export] *)

  Definition scan_st (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xc3c40) fc None m (seg_rom bsegs).
  (* [comment removed for export] *)
  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xc3c58) fc None m (seg_rom bsegs)).
  (* [comment removed for export] *)
  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xc3c7c) fc None m (seg_rom bsegs)).

  Lemma scan_loop : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evtF bsegs RNG POST (scan_st k a3).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fwritex_stdout ()) [] "#+}wp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g000OQ!s-$10S11g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17!s2%8O1S19O1S1:O1S1;g003YS1<Q!t&$43S1=f2O!s2$SS1>p,1lf1O2S1?O3g0050S1@g005KS1Ag005gS1Bf2O2S1Cg006ES1Df2p,1lO!s;$Eg006aS1Fg007:S1G!t6%7QS1H!tv%7oS1I!u+$!t|&JO1S1KO1S1Lg008TS1M!s[%92S1NQ!tb&3O2O1p,2bsO3O3O1S1Og009RS1Pg00;9S1Qp,3RNGp,4POSTg00<fS1Rf4!sa$4S1SpB1000!s+/i202a3pB1120i211k!s1$1S1Ti221npB0122Q11Q1;Q!vQ$Q1=g00>nS1UO1Q1?O3Q1EQ!tY$?MS1V!sL+Q!sG%!u2%4O2S1WO3!sD'BQ1WO3S1Xg00@4S1Y!s<$1!sE%O1Q11f0i231x!tO$3!s>-!v7%@Y!s9%f1f0O3S1ZO1i241y!sU$4!s[%S1[!tU,1f0!sq'B!xZ$A7S1\Q10!tG'!u%%=!sP0!s1-0g00A\S1]!sP%f0O1O2!t6'^Q1U!uJ$!sD%BO2S1_O<Q1W!s%$!s<%WO2O<f2O4Q!ul$B6S1`Q!y%$!xv+a!s6'I!s%-!sB&b!s,%cO1S1dO1S1eO2S1fQ1D!tH$aO2S1gQ1A!s4$eO2!s?%g00B^S1hQ1a!s<$S1iO2!xn/S1j!s['!si$kg00C;S1lg00CWS1m!s`%f1O3pB0!yG$52Ha!up$5S1nQ1kQ1l!si'!t'/!sF$op-0p-0!w~+D;S1pg00D[S1qg00EGS1rg00F3S1s!sI%F\S1t!s1%GE!s-&fS1u!v$%2S1vg00HDS1w!sC%HmS1x!xT$O2S1yO3S1zQ!sC$Q1UO2S1{O3S1|g00ILS1}O2g00J8S1~Q1qO1O3S20g00JXS21!s8$g00K8S!{[$g00KVS!xx%1O2S24f2Q!s5%2O2S25O4S26g00L4S27!z`$g00LRS28g00M6S29!s;'MaS2:g00N@S2;Q2;g00N`S2<g00O@S2=Q!sQ&Q2:Q!sG$Q!sB%dS2>!tX%POS2?!yv+2@g00Q2S2Ag00QYS2B!sL%R<S2C!sL$!ym&2S2DQ!s9&I!s9+EO3S2FO4g00R_S2GO7g00S?S2HQ2;O1Q28!t_:SaS2I!sB:TES2J!sB7f4O6S2KQ!u]9Q!uX$Q2Eg00TiS2LQ2DO4Q2GO7S2MO7Q!tc+!t'95O6S2NO8S2OO8g00UP!sM,<O2S2Pg00V2f0f2Q1]g00VdS2Qg00WDS2RO2S2SQ1<Q!s9%df0f2O2Q2RO3dg00XP!w9%f1O3O4S2Ti264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|?$9i2:4__x!#3?$:i2;4__p!sB%;i2<4__p!sB%<!|F/!#63,>f0!zH%UO3Q1@f3Q1Df2!s9%VO2f5!~4&2W!}>-9!s+$:!s+$;!s+$<f0Q1PQ!#9#1Q1Rf8f7O2O4!~/%f8O2f8!#9s$f5O6i2=7__arith!uT$=i2>7__sat12!s7$>i2?!s7&3!s7$?i2@3Hn0!s3$@i2A2NI!uW$Ai2B2Hk!s2$Bi2C2H!#9b$C!s+$!#6u$1Q10Q1T!ur$!#9t+Q1xf3O1!#9s2Xo!uE$1mp,1Sg00Z]S2X!#;t$1p,3SRCO5Q1@!uO%p,1SO2S2YQ1Ag00\KS2Zp,1S!#:{$\hS2[Q12Q13Q17O1S2\O1S2]Q!sw+O2S2^O1O2Q!#6Y%HQ19O1S2_O2S2`O2O2g00]HS2aQ10Q2^!u@$@Q!t?$Q!t:+!#9<$Q!sW%!ui$2f0Q2[Q1!#=~%2S2bg00]dS2c!tI'6!so6Q2bO1S2d!ss+g00_iS2eg00`GS2fQ21Q2]O1S2gO1S2hg00`iS2iQ2gg00aKS2jQ2]Q!#6G%Q1M!s4$NQ1>!#=X%!uY$!#3C%kf6O2S2lO1S2m!v3-3O3S2nO2Q2h!|_$hf0Q!t1$Q1pQ2]g00ajS2oQ2\g00bPS2p!s`$Q1>Q2kf7O2S2qO2O2Q1~!t{&rO3S2sO2O3i2D1o!vA$Dg00d8S2tQ2gQ2h!t0%O1S2uQ2uQ2n!t;%Q!t6$Q!t1'2l!t#$!sw%vQ1]!sc%!|3%Q2uO2Q2e!v'%dUS2wQ11!ux$1!sn%f0O2i2E1z!tP$ES2xQ1M!sD$m!#Bo%S2yO4S2z!ud$<!t+$!vp/f0O3Q2sO3i2F1l!sl$F!t@%Q!t;+2xQ2j!{J$!wL&2y!#3z${!s{+f0!sk$!sf%g00e1S2|Q2lQ1B!xb$eSS2}Q1D!s9'!#=-%2l!sD$f7S2~!sA'O3Q2~Q2q!sN%2QQ!s_%!wR%8O2S30!#9`$31!sl&30O2S32!uU'!u,<!v8%!yS%2kf:O2S33O1S34!vJ'35O3O4!wo1QQ11f1!#@A$fTS36Q11Q!sY&Q1BO4n010!s#$20000!x;&O3f1!u,,9O2S37!up&!#E`-xf<O1O1S38!#Eg&!td$9!#Eg'2ZQ1=f<O1!{N,Q39O3S3:Q!#Es7!#D%$!s9,[Q38!#Dj0Q2Zf0!|E-3;!sA%S3<!t:&O1S3=O1Q!#E^N^!uC&Q3=!s^'!sa+x!sa&3<g00g0S3>f!t9'!#E[&!tF%2O<O<Q39Q39!s?&39O2O<f8O4S3?Q3:g00gTS3@f!tn$!#Cc$=f=!u?%AQ3@!#3x$3B!yx'dO2S3CQ1fQ1jQ1nQ1oQ1`Q1aQ2_O2S3DQ!#Es'2_!#Es&Q2`!#Ec13E!#D~&m!sb%!#EN+!uw$5S3F!#EH/!sh0!sF$G!#<$0!#Cl$Q!#Cb%Q26Q!#C/%!#@q9!#@2AB!s+-DQ!#Bn%!xQ,HO3Q2EO3S3IQ2LQ2@!#@V%!#@Q+OO8Q2PQ2T!#>~$!#>r$!#>i$!uX$9!s+$:!s+$!yG%!#>I1!{R$1>!yq/f!tJ$J!~$&!#>8E!}wQ!~c$K!#Q1-!}q1!tE%!}C$!#>u%BO2fB!|u$8f?O!u[%=!#>_$!#>T&G!#>e%4!s7$Gi2H!s7&5!s7$Hi2I5cstr!#>x$Ii2J4cstr!s4$J!#?4&K1H!vA$Kf0!ze+37O2S3LQ35!xc$!}S$]!s1'f0O!#4n$!s@'!u`1;O2S3MO1S3N!uc&!#7^$!~\'!s]:=O2S3OO1S3P!#58'Q!s`$!w0B!#E'$!vk0!#5N$!t%+>O2S3RO1S3S!#5`+!w5+i2L1E!xE$Lf!to?<O2S3TO1S3U!to&!|#$1O1O3g00h9!y%E!sU'!t}8!un&!tk1g00hX!t`,!#@f%O1Q3Q!su'f0O6Q1<!sC+Q3QO2!s1&!t@'2S3VO3Q!#B#%!sA%!uT$!v0&O3O2Q1!{;$10f0Q3V!#;f%2f0g00i5S3WQ2bQ3SO2S3Xg00iL!se1!tQ'3X!sc$!#90&0Q!s_%!vd+?O2S3YO1S3ZO2S3[Q1U!#96&g00imS3\!#Hr$Q2dQ!s2%3YO2S3]!#@c$BO3S3^Q1Y!#7Y&<Q1!zv$=!#9=+0!#Vh$jJ!#:6%1=f!s>$!#DY$!t<%0!#XC$g00jg!s1$2!uh&!#XF&3_Q3!vG%1!tV&1>!sO&2i2M1m!sN$M!vD%S3`Q2d!sQ+f0!#W}'3aQ!ue%bO2g00kJS3c!#9g&!#:M+g00l0S3d!#:U&=Q3`g00lPS3eQ2b!t&$!#B#$dO2S3fQ3ZQ3bQ1\!se$!sn+N!#;+/=Q3ag00m7S3gQ3YQ3Y!#:F&YO2O<OB!#Yg&_O<f0O4Q3^!#>/2B!#<N$h!#>/&@O2S3i!#>/1BO!#>//iO3S3j!#>/Kh!s?/!#=l$!tD&kO!#=lUBO1Q3k!#=l=Q3>fB!u,+!#=g&B!#=g+iQ3i!vG'iO2O<f>O4S3lQ3jQ3@fCO!#=b,C!|j%mQ3BQ3Cg00mdS3n!{#'kfCO2S3o!xh$nFS3pQ1@!#=L%3o!#6C$!yt+3oO2S3qQ3o!}C%@Q1AQ3o!#Bf%!sO%q!{f$!{o$!|5,kfDO2S3rO2!sJ$!tL+df0O2S3sO2Q!tG0s!tG3sO2S3tQ3s!tG/s!tG0t!tG7df1!}J%1!#@@/3DQ3EQ3FQ!#?+&!s%/!x9-!s%+pQ1qQ1rQ1s!s5$w!ww'!s%5U!y/%uO1S3vO1S3wO1S3xO1S3yO1S3zO2S3{!so03yO2S3|!s:1xO2S3}!s:1wO2S3~!s:1uO2S40Q1t!s:$vQ1{O3S41O3S42O3!s$%Q1}O2!u;3!tS+3|Q!sQ%!sM8!t#+3!t#$3!s[,!tU0vO2S44!so&!sq:!sc544!sl'yQ41!t}2!#`F&!s;&!#C`'!x<$!#`E&n`S45!#9Z$!#`@&5O2S46O4f!sR+!s=$4O2S47f3!s5&6O2S48O4O4!#DWAg00o>S49!#D\8!#^a7!#]W:8O6S4:!#EPA!#`P$JO2S4;Q2A!#E[&!s=%!uR$<!s4'bO2S4=O3S4>!#EV%O7!ta<!tC?4>g00obS4?!#FI-!u;99O6S4@!t9%!#a{?Q!vRh:O6S4A!u5B=Q2AQ3I!u{E!t29;O6S4B!t2G!v<+!uvG!xVA@Q4?Q!#fA+!#lo'4CO2S4!#dG'4E!t5_g010IS4F!u8$DQ3HO3S4G!u@$F!#Ky3!u<V!za&!v4'S4H!suDI!vJ\E!t4+I!x8;<O6!uHb3H!t:$D!v<h<!v<$!x:,J!#iYB=O6O8!s$1!#PTFi2N4__x!#DL$Ni2O4__x!#DT$Oi2P4__x5!s4$Pi2Q4__x6!s4$Q!s+$!#Q4%i2R4__p!sj%Ri2S4__p!sj%Si2T4__p!sj%Ti2U4__p!sj%U!#</G3pQ1@f!#HO$1f3!#iV$5O2S4K!#=h,4KQ1BO2f7!#=\$!sZ$9!sZ&6!#Rm%2!#T5,4Lf3O2S4MO3S4N!sm$f:!sV,BO3S4O!#>>$AQ1B!#8B$P!#DG'f7!#DB,1>f4!t`%QO3S4R!sm&7!sm$!#gv'f7O2f?!sw&!sb%f7!#?j&f7f8O3fC!#|k4!s+D!#Tp0N!s+$O!s+$P!s+$Q!#U0-!s+$R!s+$S!s+$T!s+$Uf0g010lS4SQ1DfL!$$8$!tx$>Q2kfLO2S4T!#Aj%DQ1BQ4T!u1+5!u^&D!#Ap+!wL$f7Q1=fNO1f5!sx%Q2df6f8f:f;f<fIp,2L1p,3LENOD!#UV,G!#U4&V!#UE%!zz%Vi2W!s7&!{,%Wi2X3z!#m[%Xi2Y3H!s3&Yi2Z3z!#n-%Zi2[3H!s3&[!#V%$!#Uy0\2E!#VA$\!s+$L!s+%!#LR%L!x_$1!|~%!#SE<@O2S4U!#XO'Q1pQ!$#`&O3Q!#hW%g!#Rv-f2O2S4V!#@z$!#U2:AO2S4WO1S4X!#SE+S4YO2S4ZO2!#T<6U!#V0%2r!tE$!#i<$g!#^{%4[!t<%O1S4\Q4\Q4VQ4ZQ1]Q2]Q4[!#ib%4\O2Q2t!t%'oQ2\O1S4]Q4]f2Q4!#N#&2]!sV']O2!#T+$g011IS4^Q4XQ1UO!#S|'1f3!uQ%f0!#U],!#T3%!sa$1!uq'U!vy&!uh&O3S4_!sU$!sD$!sr%f0!sb&EQ2e!wY,!w:$2f1O3S4`!w{/!tN,Q1Uf0!tL/F!#L{&!tL'4`!#WJ&4_f0O6!s@%g011iS4a!uO'!u<,g012@!u#-!#Q,$O5O6Q4Xg012^Q4XO1!#7D$!#ml&rO2O8Q!#YHB4`!#YC,4Z!#Y'%e!zV%i2]4rest!s4$]i2^1c!s1$^!#Tu$n10112F0102012112E12Ff0O1!{D%i2_2l!{\%_!s]$Kf0O1i2`1bn200212`000010211000!s'$i2a2b!sZ%a!s+$`!u8'{Q2vO3e!#o60Q2zO3g013B!uV,!#nu,5O6!#sJ%2m!uz/!xd%4!sa%a!v9-!#pU%!s^$!tE%n!tE%O8g014?S4b!#x,%g015DS4c!#uS&2lO2O!vu+O4S4dg016f!#x\,!#tQ+Q2l!sP'!#xb$!#V428!#BJ$e!#V4&6O2S4f!#V418!#V4/4fO3S4g!#V4J4eQ!#V43!tD&h!#V4V8O1Q4h!#V4A8!u,+!#V4&8!#V4'4fQ4f!s?&4fO2O<f4O4S4iQ4gQ3@f9!#V4-9!#<O$j!#V4$!#SC=!tV'!#kF2!#N8$5f1Q!#N^%O4S4k!#k[C!#DL9!$,%BDQ2LQ4<!#BG'l!#C@-!#E1E!#l],4<Q!#lM$DO3S4m!sy+n!#l?O!v7,@f2Q1D!~-%S4o!#?s&!#@]%!yw-!#9B$p!#oN/!#lF/f0!#?k%>O2f!zu%;O!#jv$!#k;/!s+$!#<o%!s+$!#;q/Q2eQ10Q2b!#88$8SS4qQ4aQ1NQ2q!|o-2!#aX'2g018mS4rQ!sP%2m!sK,S4sQ2b!uK%2Z!#Yp%2lO2S4t!#C0-uQ2dO2!#dB+4q!zv$Ag019XQ4sQ4uQ!#bT6Q4^!#bO+2Zg01::Q2mQ4t!#b8EQ3gQ2l!~j$!#;2$lO2O<!#4n'!tm&!|:'!t{,vOB!#cX%3fO<Q!|00!{y+!#]\$37!#]R2!#D='!#]R&7O2S4wQ37!#]R-7!#]R-4w!#]R23!sQ$!#]KD!vF,!s%&!#[&1!#\/&!#[|'!#Yh'40Q1|O3S4xO3O3S4y!#[m:}Q4x!#Z25S4z!#Z16Q47f2Q!#Yu&3Q11!#Hq${O4S4|!~]C!#V0g7O6!#NUG!#x1-E!#Ry%}!#T@&6O2S4~O3S50!#VTC!#ZqB!t>&!#S''51O7S52O7S53!#Y:C!#UU_Q!#UB%!u['4~!#E+$!tT$4!#TY|4~!t4+5Q4@O7S56!#X|`D!u>$!#UX'5!#8,I!#XH%!#7y$S58!#U2/!#SjP!s+$N!s+$O!s+$P!#89%B012<!s+$R!}N<!#R&$5!#FE%0Q4M!~k&!#Rr'0!#Qf$59O2S5:O2S5;!#8<%5O2S5<!#@#'f6!#4Y,5=Q4QO3S5>Q1@Q4Pf!s`$?!sz&5f6O3S5@!#7C$f5!#9b,6!$&o0!#QKW!#QE/f0Q1Df@!#Q'+4U!#Py/UO2!#o'%!sK%Q2df5f6f8f9f=!#PO%=!#:j,!#:d4V!s+$Z!s+$!#Oi5O4Q2^Q!$;E,O9!#E;%hQ4d!$9V%2vO2O3g01:]S5Ag01;8S5B!wn'!#U;&0O2S5CQ1D!$&[%!$V8$9O1O1O1S5DO2O2S5E!xb$^S5F!#LR&5G!sm$G!#M9+O3Q5Ff1O1!vs-3S5H!#N2%5HQ5G!s2%g01;YQ11Q!su+p,3BYTO4Q5HQ2|Q!$6e%Q2}Q31Q32Q2~!s:'!$7I$!#9J&!$7I'33Q!$8&,3!#9t+1B!$6E,!#}q&U!#QR,5I!$6C0S5J!x8%5JQ!uu%!$6L$3MQ!$6B6>!vF%K!#H'&<O2S5L!#H'1>!#H'/5LO3S5M!#H'J5K!#H'4!tD&N!#H'V>O1Q5N!#H'A>!u,+!#H'&>!#H''5LQ5L!s?&5LO2O<f:O4S5OQ5MQ3@f?!#H'-?!}r%P!#H'@!#Gz3!#Go%!#<3+!#dy\!#lS+!sSB2L!$4k%5DO2S5Q!#;S,!#618!yy,!~\-!yJ&0!~>-!#F&G!wj$!$1k/MO2f4Q5Ig01<;!zv1Q4rg01<VS5RQ3U!#El%D!#B/&TO2S5S!#E\15R!xO$Dg01<nQ3UQ5S!#E,I3TQ3T!#Vt&TO2O<!#D`-!xe0!xV+!#D`%Y!#D`2Y!#D7'3]Q3Y!#DU-Y!#DU-3]!#DU2!#6T$!#DUT!#CB,!#BsD!#@3f!#?SD!#>_D!#>2K<Q!$Uq/5T!#>#~!#>#15;Q5<Q5>Q5?Q5@Q1Df5!#<ZzF!#f_2FO2S5!#<d/5!#<d%HO1!sU%!#<d-C!#<dhO5!#P5%!}^$!#\f;!sU$!#\`'!#9}'!$N5%30O2S5V!#9[%V!#37%S5WeQ5Wg01=!$9/%37!#9b2;!#8D$X!#9b&9O2S5Y!#9b1;!#9b0YO3S5Z!#9bKX!#9b4!tD&[!#9bV;O1Q5[!#9bA;!u,+!#9b&;!#9b+YQ5!#f=&5YO2O<f7O4Q5ZQ3@!$I:$!#9_&<!uf$!#9\A!u0+!$'414Q1|!#O_%S5\!#Ob+S5]!#[,7{O4S5^!#[$Z!#:SE!#w:'!#Z}0!#JmVEQ2A!#[v+!sr,!#OG9n!#3xAmQ2L!#Kd+!#Jx$!#3qL!wI-!#EX&1O2S5_Q4!$6@'f3f1!#t6,Q4M!|:%4Mf4O2!#3g3!#3U1f0Q2dfA!|/$>!~U&5!~U-!#\#H1@Q3LQ1DQ37g01?YS5`!$\o+O2O2e!},%!#kz%!s?$g01ADS5!#g%$!#j6$NQ37!#pr1!~f,7O2!#qL+2Z!~O$!}o'!$Jx-3O3Q3?Q3:Q!$Q2%3A!{NI!#B22!#bq,!yH@!#aR&2DO3!yS$!#Ph$mQ3H!#SZ'!xaG!tV'!#4L$U!uZ$J!uZ-3!x+/f0!$M5$O2!wsU!#>q$9!t/$3!t//Q2e!tJ$ZQ3M!#{G-1!x&3Q!w}/!$J0,!wx1T!wx-f0!wj2!uj$Ef!$x,';O2S5b!$IE&!t;=N!t;:M!y5/5b!y$32eQ1;g01AaQ2oQ1:!#mR%!va%S5cO2S5d!sA&1>Q!$s2%!#Kf$eO2S5fO2S5g!$gl&;f0!sn+Q5c!sY/=O2S5hO2S5iO2S5j!ua&`S5k!tT%!s_/g01CNS5lQ1:Q!t1%m!#:}$nQ!sU7Q5e!sE%oQ5kQ1]Q1;Q5oO2Q5ng01D8Q5eQ5cO2O6!s\-!t'%dO2Q!t''pg01EoS5q!sy$m!sV$!uL$Q5pQ5oO3e!s5'g!s5%g01GdS5rg01HLS5sQ5dQ5fO3S5tg01I8!s6&!sn-tQ5oQ1;eO3g01JgS5u!$mA2g01LVp,2ra!tz2p,2spO2!vo$9!zW$2S5vp,2gpp,2t!s'$0p,2t1p,2t2!w{'H!%'Q,!${@'4!s+4!s514CO1S5wO1S5x!#Ts$!s$>2S5y!t<%!yM'z!s5'4wposO2S5{!t]&!xp%|!tk'LO2S5}f<p,2a4p,2a5p,2a6p,2a7!sy+SO2S5~!sY'BO2S6!y|&!yk$61Q5dp,2s6p,2s7p,2s8p,2s9p,3s10!s+$!v1$3p,2t4p,2t5p,2t6OOp,1F!vF7!vO/!v[5!s;-!vF$62!v57S63O1S64O1S65O1S66!s@,7O2S68p,2fcQ2HQ1;O1S69!#wj%N;S6:Q1QO1g01OjS6;Q13Q18O1S6<!tv$!tR/I!x8:!u92!sD/JO1S6=!tx/>!u35?!s95@g01PMS6AQ6<Q6@O2O3S6Bg01Q@Q5sQ!tv&!t+$CQ1HQ!yV$6DQ6AQ!s7%!s{$2O3Q6;!s8&1IQ1KO1O1!sK->!sK36=O1S6E!sI&6EO2O3O4S6F!sh$6O1S6Gg01QlS6Hg01SQS6IQ1;Q!s+@g01T>!w@&JQ2iQ1;!y'%2Q6JO4!s8+a5!s83t2O2!sp'!s`,s7!sN&O4S6K!s=+gpO2S6L!tN1!s\&Q60!sZ&S6M!s9&5|!t'63s11!sP+N!$Gh$!t-&raO2S6O!u\7!tj,a7!u:0Q5z!u889!u8-P!ue,0O2S6Q!u895d!tf+R!s9'j!t'7t4!sO+SO4!u9$69!wh=!u2-!wX1Q5y!u288!u2-T!tD,!wD$U!wD:1!t$2}O2S6V!u263!u2+W!wC,Q5vO2S6X!u5>Q5~!t12{!xL9!xv'!y|/1!sQ,!ud4!zd54!w;8!zz'!v6%YO4O4!#5I7IQ!#4L+O2S6Z!#4I$!#4A$Q!#4<%O7Q1]Q2fQ12Q6<O1S6[O1S6\Q2iQ6[Q6BO2S6]!#HM$6\g01TkS6^Q1QQ6!wd$]O3d!sh$Qg01UmS6_O2S6!$/s$Qg01VMS6aQ6BO1Q6_!sR'fg01WMS6bg01WmS6cQ1!tp$dO1S6e!tI$dg01XYS6fQ!sD$Q6FQ6GO4O2S6g!t\&eg01Y9S6h!t,&gO3dg01YjS6!w^$!~m$[WS6jg01\_S6kQ6H!xG7KQ!~&,!}i'!#AS3>O2S6!${\$!}d&!}W,PQ!|Y,!|@&f!|o$mQ!|#%S6n!|&6TQ!{+;!#;N$>!t<%JO4Q6VQ!ze&6XQ!xb-!xC;O2i2b1!$5f$bQ5rQ!#@U%|O3Q5jf0O5g01]fS6o!$:z%!tC'O1S6pQ6p!$35&3OO2S6qQ5!$^g&1;!#k{%6!}=$r!#W/2?!#9M$s!#Fi&=O2S6t!#W/1?!#W//6tO3S6u!#W/J6s!#W/4!tD&v!#W/V?O1Q6v!#W/A?!u,+!#W/&?!#W/'6tQ6t!s?&6tO2O<f;O4Q6uQ3@f@!#W/-@!#W/O!#Nb1!#VS-!#x;HIO3S6w!#Ne,!s@'2DO3S6x!#{X&!$w=$!%>0'6yQ2EO3!#O6O!#Tq3!x\&f0Q4pO2Q2Z!s3$f!$JB$!|d+2O2S6z!#OV2!#T\&fEp,1lp,1SO3!#O`R!$?9$1;Q4cQ6qO1S6{Q5j!#Id+!s5$!#I'$Q2a!sO&!{['RO2S6|O1S6}Q1;!%7a6!#3P]?!#U|$!#3M-!~|W?!~|^!$QF$`!#P7'^BS6~Q6}g01`0Q13Q62O1S70Q6;Q70Q1BQ6A!s/%O2O3S71O2S72O2S73!v>$<Q2f!#BU$74Q2fQ2gQ74Q!$?j'f0!$?V+!u:%g01`XS75Q2\Q1:g01aCS76!s1&lS77Q2\g01bJS78f0O1O4O3S79O2S7:Q69i2c2bs!$C]$300021112c00!t'+cJS7!vG$!%4B,3YO!u%$<O1S7=O2S7>!#Qe'7?!#Ue%!#PO$6}O2S7@!{/&!uJ8!wL&0O2S7A!uU-!tn$!th6!t;+E!#RH%6}Q7?Q2aQ2h!s|3Q6|O2!vQ/!%8-+!sP,!zm-YO!wu$B!$C\,7C!t=&DQ1]!t116}!sN/DO2Q!%9',!vR3R!vR%E!$H>$2S7Ff7!$#6'7FQ7D!|N%!%8g&!sl&7<!%8J$7GO!%:=&!vd-f0!vE<!{H%!x&44U!|C$!z6$H!uP+!vg%7=!zB&74Q6mQ!sF+`Q1]Q74Q7>O2Q!z%'Q!y|$Q!yw$Q78Q7G!ys%g01dmQ7<O1O6Q7Cf0!%&e%K!wX&7@O2g01f^S7IQ6}!sM$2ZQ7@!{z$g01hOS7JQ7@!%>p$!yK@!s_&7!~e%!yQE!v2+7E!ux%K!#4u%!t2973!zMGK!#X8$i0S7L!{Y%g01iUS7M!~G$:Q71O3S7NO3S7Og01j@S7P!zs$0!sA$!u\'g01l1!tI+O!$>T'2gQ7!#8j$cS7QO5S7RQ!u//!s5$Q74e!#]F&Q6~Q7B!v4$S7SQ!#\j,!{P,4UO2S7TO1S7U!}r,V!}r07BO2S7W!#9{&;Q7AQ!sT+!}3'7BQ7V!#\B%7BO!#YN&7WO2Q7IQ7B!xO+W!#sO$7JQ7W!xJ'!#]>-7W!x7'7B!#9T+7S!s5&!v{%7BQ!vh%XQ7P!s4$!vc/1;Q7XQ7B!#\1'mbQ6b!ux$0O2S7Yg01nCS7Z!#9y$O1Q6f!sD%Q7U!~&/[Q1~Q7YO1S7\g01ol!#:R&!#a2$Q7T!$C;2p,2RSQ4vQ2SQ!${>/!${/&!#@5`!#obO4IQ!%Q50!$q8V<Q4?Q6wO!$'^F!#AE$6w!$Ko$4?Q6x!#ny,!#nwZCQ2VO!$$H%f1Q2Zf1Q4MO2S7]O!$IV&7]!#F},2Zf1f!yY$!$Kz;Nf0fH!#AB&fE!$KtTO:g021\Q7YQ!y],O2O6Q5B!s;1Q1p!s7$[Q7\O3O3Q!#cS4!#A0[A!#A0/S7^!#MZ@!~W/W!#;%$_O2Q!#Vj;!#AhBA!#Ah=S7`!#Ak?Q6;Q!#`75!#_w4!#b;05w!#_X37a!s95bQ!#_f$7b!#B>$cg022=g022iQ6_!#^s%!#_[-!sk$!sQ$d!sD36DO2O3Q71O5S7eQ6G!#F&2!w=D!#<l4WO2S7fO2S7gO1S7h!wL2!vZ+!#eL5IQ65O1S7i!ud,jO2S7k!#Eq8S7lQ1]Q!#W#'7cO2S7m!#W#&Q!#Vz%ZO2Q7mO3dQ!#Vj&Q6aQ7c!#Ve-!#VH&Q!#VC'!v,$O4O2S7n!#VC&Q6h!s^%7nO3dg023U!t0$!t_%!#:t$!#7j$_!#7j%o!#6C'7QQ7h!vY$jQ6bg025IS7p!z/$fQ2]!$@=&S7qO2Q6fQ7pQ7qg0262S7rg026[S7s!x@$;Q7df0!|g\B!|g2t!|gL3K!#B5$!|d]B!|d@uO4S7vO5!y5$!#?P%Z!#Fd&GO2S7wO3S7x!x|'!sP$mO4!%;\&!vy$kQ7lO2S7yf2g027KQ7yO1O;g0297!#4i-2\Q7oQ2]g02:kQ7rQ!v|-!#D0'f0O3Q!ta,!tH-O1i2d1v!tG$dg02;S!t$%Q7oQ7_!xd'f!%A}$2]Q6!%Xo$dO6!#?g%7fQ11!#P<E!wfD7A!|p3u!|p&!|F;!#O9%E!#7UB!~[D!#A?%!~K$z!~F6S7{!tW>!#5}<!#oE1!#q=4!#6=3!#o4$S7|!#6$-}!#6;2!s$3S7~!#6K&~O2O3S80g02=AS81g02=m!#6K6}!#n[32!#n{-!tP$!sF&13!#oh$8!$|/$4Q5xO1S83O1S84Q6AQ82Q84!tG%5O4S86!#7$%!vU&2QQ1;g02>_S87!w0$zQ5}O3S88!#6<3!#tJ,63!u\289O2S8:!sZ6!#6h,8;O2S8<!$KK18=!#g/<!#6v'80O2S8>!#6v17kO2Q8>!#6v280!#6v@!u{$O4O2S8?!#6v-!s^$8?!#6v$?LS8@!zI$!~P$!|AS!#H_%!#Qn&KO2O2S8!|V;f0!#df:!|U$4!wn%Q88!#8K&kQ7MQ82Q1:Q85O3O3!s?-wO3!w%-101Q8=g02A9S8B!si$jQ89Q8;Q6G!y5$5!#ab%89O2!s1';O2O9O4Q6oQ88!tL$]Q2Qf!wL$C!w0&!yG%8A!yG$!%S0$Q!sA0!uz2rO2O2!sS,!#]\pEO!#]\3!wcK!$BE$!sg&S8D!#9t^EO!#^DC!x9$f1Q8:Q!{r3!#6J:i2e3HnlpB112e!%UA%!w':o!w'+S8EQ2RO3!#gI&LO!$K8&1L!$,o&}O2S8FO3S8GdS8HQ8G!#91%8F!sO$!#pD$2BjS8I!sZ&!t>15UO2S8J!vX%K!y6%L!tE$!#8N$f1Q1L!$2w'QQ!sm+!w,$1LO2S8M!tu%!%#P$8K!tG+Q8If0!sJ&N!sz/0Q8Jg02CGS8O!s1%E=S8PQ8J!#ll2H!#3~$Q!#ll&FO2S8R!#ll1H!#ll/8RO3S8S!#llJ8Q!#ll4!tD&T!#llVHO1Q8T!#llAH!u,+!#ll&H!#ll'8RQ8R!}}'RO2O<fDO4Q8SQ3@fI!#ll-I!#llI!$xR24!$D;|!$x:+8U!$OuF!$W`/!#TV@!swHg02FgS8VQ!#nE+aO2S8WQ1:O3S8X!t=+S8Y!#TBBQ11Q5EQ1@Q5_Q1Df1!%x8'!#S[+f0!#451NO2S8ZO2fE!$>\T!}<%[!|{/8J!|O&\!~j&!#Un'!|p'!$z`$8]!sF&<Q!%0v'8^!#JN%8_Q1Z!sX,!%h?$8`!sX$S8a!#w#%8a!sd&3f2O3S8b!$d0&2GJ!t4%f1n20!#5G&12!s-%!{e%!%\|&8c!tq&8_!v?$M!s+$2S8d!vH4H!ue%eQ1L!t}%f!~4&!s9$O3S8gp,2FDfI!#8>7IO2S8hO2S8iO2S8j!#3A2K!}{%k!#3A&!sV$l!#3A1K!#3A0lO3S8m!#3AKk!#3A4!tD&n!#3AVKO1Q8n!#3AAK!u,+!#3A&K!#3A+lQ8!$|C&8lO2O<fGO4Q8mQ3@fL!#3A-L!#y/L!$Hh=!#3DO8UQ5TO7S8o!~H+8o!#^UH!tY'@Q!$lm%!%[E&!}P+!#^-$S8p!#^/4f0!xm$QfN!#xCT!#:r&i!x{&!$G@;!%>S'JO2S8qO1S8r!$G&%S8s!%;D%0!%@#-!tc$!sT$t!$GU'S8u!$Hn/=!#<j-!tI>8h!$Nw21L!t:,8l!$H^2!su9!tv'Q1LQ!tW%S8vO3g02G!t7%!{`%g02Hd!s0'ITS8w!t'%1Q8w!v29K!$P2,!tn6!v&&KO2S8x!ty0S8y!t4$KDS8z!u%'Q11i2f1s!xL$fS8{g02L1S8|!sG-!uX-O1S8}!u2'O4S8~g02LXS90Q8{Q!s4$MNS91!sd2!uV&NES92!sa&O3Q!ub&Q8yf0O7Q8xQ8xg02O4S93!va$xO2O9i2g5lemm!&A\$gf0!$OA+5`!w0%O!%L^-9!%Au,0Q8x!#mr/0g02O`S95Q8rQ2bO2S96!~{$!#4t,0!#4t0!sg'2Q4r!sN/Q96O1S9!$Ti,S98Q8!$/s-g02P7S99!$i?%8qO2S9:!%lj$9;!s_/<!s_&!#6%H98Q9<Q3!#8k&!s%/2Z!#5k:!s1,!sJ$!s%$]Q11g02P!&8d$1g02Q7!#ih$0O2!#[,'!#:+%Q97Q9;!#7/Q96Q9;!%4c7g02Q[S9!%4e&1=Q99g02R;S9>Q8rQ9:!$ndI8qQ8q!#7N&q!$nd0BO<!w,'!s-+4vOBQ8tQ8!$24&8tO2S9?O<!#;;2L!{W$9@!xD1!#8@%!y:/tO3S9A!x,L@!#;04!t9&B!#;0VLO1Q9B!#;0AL!u,+!#;0&L!#;0+!v'$9?O<fHO4Q9AQ3@fM!#;$-M!#;$,!%o~-MO2S9C!$rJ1!s7$!vL%!{_%9CO2S9DQ9C!$rU,9C!$rU-9D!$rU28ZO!%i5$2R^f0!|C&E!t7+!s9&!se'9!sI+Ff0!t4-!%pL$!sL'FQ2d!t3%S9GQ99f!%w/%9H!v2$!%9>R!$gu43!%8V-!%ov93z!~R%I!%9vHzO3S9JO!%le0!%nd:}Q!sQ%!%ndA|O3S9K!tz=9K!sY4}O3S9L!%pH$9M!tW;|!uJ-!sP$N!u%F!ut6{!uf@!%p2-9MO3S9OO!%ow8!sm+2!%<t5!%<z%8f4!%HM+f2!s2-!sI+!%pK%3Q46O4O4!%=8p!%;`I!%<a$7O2S9P!#OM,!#|uV~Q4?Q!sl+!tLG!%:J'!%o9t4@!tOA9P!%nvJ!sl?3I!%+AM!tA%!%o,r4=!#T|&9Q!su`!$Co%=!%=F$9R!%nhP!$'e;4A!u]b4~!%l8/!%$WH58!u50S9S!%lFR!s+$!%$Y4!%k~/!s+$R!%kCL0f5!#9;+f3f5!#9:&f0f3!#:E&!sX$8Q!%js%Q1AQ4!%89%!%jo%4PQ4RQ!%?Z$<!sh+8f6!#?4'5=Q1>f7f8!$GK%!%%v@!%%|H!%i}5!%&&$V!$fj$!%i6,kfVO2S9T!s;$f7Q2d!%iC&XO1Q2d!sY%!%&'%:f;fS!$vV%?!#Ob,!%&#4W!s+$X!s+$Y!s+$!%?w?[Q!#I<%g02S@S9U!s6$!#OX&!$6D%1Q94Q8tO3eQ8wQ8vO1g02SbQ8sQ8ufFO3O6O2i2h3SP!%iM$h!$0V%e!s+$K!s2-!s8+012eQ!#Zg%EQ6_O3Q!#ft9Q8L!sF$!sZ$!#fE4M!sc%!#f25N!s]/0Q8JQ!#]$-\!s^%!zC&!#\u']!s=&FQ8^!$$5'9VQ1FQ1ZO!t&+`!sM$S9!&Ez%Q9W!sY$b!sY'g02Ui!#\ZC!&;-&9X!tV&9V!yK$4!s+$3S9YQ8f!t#$gO1!$36nIO2S9ZO2S9[!#nhJ8j!#nL'S9\O4S9]!#nRS!tE$^!#nUB8<!#|/M!$l,=!s%$8!#xn1O1S9_!s95`!#{a%9`O2O3S9ag02VJS9b!$kq%!$kF%4!$kF%S9c!#{L+!sv$!#{l+!sA+!#{4$!$OP&!#Lp%!$OU%!${t+S9dO4S9!$3V0!vzUQ2ZfI!s~-2S9f!$,T<9gO4S9h!$r/=IQ64O1S9iO1S9j!vI+2S9k!#{kE9aO2S9lO!#{k08<O2Q9l!#{k29a!#{k@9!$3c'9!$4]&eQ6h!s^%9!$4Z$!v#$1!#{i9!|$OJO2S9n!#wgZ8q!#wb$!|7+o!#w`I6m!wq<p!{}&!w?;!#V$%!$bk&9^Q!$K0'9dO3O3S9qQ9fg02W6S9rQ1;Q9q!yK+!#u[%!}L$!yT-!sW&TS9!sx%0!sr$Q5q!y{06O5Q6o!#4G6!yr&9k!~%WI!}~6!s>6I!s%7c!~0't!~;,u!~H/vO!~[4!$?149x!~n'x!}Z%yQ!~i/!$v\'1HQ!sd$!~\,!sA0v!sA,!~S%9uO1S9z!~d&9z!t'%{O4S9|!$?75!zwD2ZQ9Z!$b?+O2S9}!zx09\!z?%!~O%~!$o59!~?,S:0O2S:1!~BGyO2S:2!~B29kO2Q:2!~B4y!~BB|!~B':3!~B0yO1Q:3!~BZ6m!$=O&:!v+%o!$&#TQ2Zf!%5V-2S:5!#6W<:6!}d&!va;!}d3[!}d-{!}d$:7Q9}Q!}_%:7!}_4[O2!x_/!sR$!sn%0!sh$Q5q!y&1!}[>~!ty>!$9gBI!}a:!#=07!s2$!}I%S:!%y[$:9!|~-::!}93!s$3S:;!}I&:;!|D$:<Q81g02YDQ!%%V/6O1!$9Y-!t$$!#=351HQ!tP$!sA&!$9l'!t|%!tr%!tF%=!$9s%:=!tF%>O4S:?!}d&!|a'!$9s%Z6S:@!$/5%5zQ9fO3O1S:AQ68!#<V6IQ9i!uY/BO2S:C!$9L1:D!}CF:<O2S:E!}C2:1O2Q:E!}C3:<!}CA!uT$!}C%F!}C/!s^$:FO3dQ!$9G=!#4cGn!{&/!#4`0!}Z&!|X'!$9GI:A!$9-%:1!$9G+:>O!$9G+:1!$9G6:DQ8BQ:AQ:0Q67Q:B!$9B%:>!#f+%67O!$9B&:B!$9B+:AQ2QQ!$98'!xd/:5O3!&v#&Q!sF6!#3]'L!#3]0G!s]+!$9Ge2Z!#@d-M!#3;0!#@kX9C!#@k/!#6IX!%CX,S:HO2S:I!$9]J68Q!|'3!$9]<i4HendpB112i!$9^'!wL8K!wL/!}f%J!$7n-!$9W%zO2S:!#Pm,:@!$7|$!sE%:IO2S:LO2O1S:M!$81/p,1lQ8O!s,%P!s,$!#oR1N!~\%!#y7'LO2S:O!#o]1N!#o]/:OO3S:P!#o]J:N!#o]4!tD&Q!#o]VNO1Q:Q!#o]AN!u,+!#o]&N!w'$<O<Q:OQ:O!|e'OO2O<fJO4Q:PQ3@fO!#oe-OO!$8&z!$7;D!$6=$8WQ13Q1dO1O3S:R!#`{J!#dA?H!$8r/!$+v+Y!#_`D!ud$Df0Q1iO!&Hv/1!#^J%CQ1Df2!$7I2!$7O,!$cv$3LH!&F\$!$+|T!#4^$S!#YC'!{r$!{@$!{t&G!|Z$1S:T!|X/:LQ!|M1!{T$0!sP%U!$AN0:HQ8O!s+$PQ:H!|@3O!zz%V!|@'MO2S:W!|@2O!|@1WO3S:X!|@LV!|@5!tD&Y!|@WOO1Q:Y!|@BO!u,+!|@'O!|@,WQ:!'Gi&:!'Gi$KO4Q:XQ3@fP!|@/P!|@E!#e^0!#r}1!#ua31y!#sX$:ZO!&cD4!#r=1!#qf&!s632Q4{O!#qvE!#kfa!#kX%!&+~'<!%0:,!#kcW8UQ2NO!%`\dLQ!#3@5!$E4[58!#kz&:[!#lRDLQ!$Cu,!#lMY;!yI1C!|x+f!%ZZ,S:\Q1>!$B5$O!%aC$C!#l-$Df4!#4^%!%jx'Zf4!s`/]!sM$Q:]!#4g8!#kLB;!#k-$U!#k-&=fWO1!~z$Uf6f7fR!#5G$O8!#5BX^!#5B5:H!#4h$_!#5:$5A!sH42ZfN!#Cj0`O1S:a!$Ex'2Q!sQ-O!sQ1b!#i5%1000!t$'!#hE%:c!t9,:bO1S:d!#6<%!#hJ%ZTQ:`O1f0O4Q:cQ9XQ9Y!#?p%2ZfP!w>/ef1O3S:fQ1F!xB%!uR%eO3S:gO1!%?l+!%?d$!#E'+Q2ZfQ!u%1h!#EM1Q!#EM-S:iQ!%?|4S!#6R$j!#7p&QO2S:k!#7p1S!#7p0kO3S:l!#7pKj!#7p4!tD&m!#7pVSO1Q:m!#7pAS!u,+!#7p&S!#7p+kQ:k!#7p&kO2O<fOO4Q:lQ3@fT!#7p-T!#A2d!#3R?BQ11Q6yQ58!%gZ-!s=+4<O3S:nQ6y!%?XI!wS+!y=/3;!%?L$!y--0!#KU/!%?H%f0fY!&UO%!%?4V!#IF$:hO2Q1;e!s5'i!s5%S:o!%?4'!#fq2Q2ZfR!{x/pO2!s\$!#NEE:!$`-VSO2S:qO2S:rO2S:s!#MhaS!u2/tO2S:u!#Mh=S:vp,1FQ!%^N&!$oU9`fSQ:p!u58RO2S:w!vB%!~&1T!|d%x!~&'!sP$y!~&2T!~&1yO3S:z!~&Lx!~&5!tD&{!~&WTO1Q:{!~&BT!u,+!~&'T!~&,yQ:y!~&'y!~&$PO4Q:zQ3@fU!~&/U!uf$!tj+20!%1NM9S!$'WH!&Io/D!~,'!&Ir%:|!}|+!%0RY!x4$3;!'6C$2!#=y$<Q!&<U$>f2Q:\O!$&%-!%084U!#R\$=fWO1f2!%0;/!%ru'!t9%!$SrRg02[5S:}!#B/UDQ2A!#B/+O!&1]C!$Te,!#CG9!#BrH!&Hu+!%|}K!wO/f1Q3;O3Q4!'o2%Q8p!#B;/!$Mn-:~!#B;%~f3O!%|{=!$Ux%Sf2fP!wd'!$MQ&0Q1NQ:wO1S;0!$Qc+Q:pO2S;1O1S;2O3S;!~K'!$D7$:wO2S;4!s4&;1O2S;5O3!'>9?3_Q;0Q;4!$JaI:wQ:w!}8'wO2O<Q;2Q;5!seJ;1Q;!~8';!~4'!$GM$;1!$GC1!s7$!uU%;5Q;1!$F&,;1!$G8-;5!$G82!vL'tO2S;6!~g%!$H[-TO2S;7O2S;8!tA1!&Yd2!sK%9Q;!&Yd-;!&Yd/;9!tL+S;:!'9\/UO2S;;O2S;<Q!~6,!s%%!$EG944O3Q:Z!#O^%S;=!sP&5\!s/&;=Q5]!$C1=!&Y#$!$Bw,4{O!$Beq!#MHB2L!&d00~Q!'QW+;!'2y&!#6YF;!'3Na;>!$@Y051!$Bst!v'L4~Q:|O3S;?!uxH!#6#$!sS+!ux[?!&HnND!$CS<4J!$?KVQ!{Y/!|w/1>Q1>!#R&-f!|M$@!|d'f0Q;@!}%/!%Pn$Q59O2!#3,11>f4Q:\O2S;A!se+2Q;A!se/A!}h-f2!#35+!s7&f3!$?:3!$>z7!#7X%Wf3f1f2f4!'Vb&i2j2z!#Gs$ji2k2H!s2%ki2l2z!&@:$li2m2H!s2%mO4Q;!'Pj&1NQ:qO1S;B!s4$F!&UG$!$c0'!&UP'O3O!'qh$!u+$!$em;;B!$fS&;C!$c{%:r!$c{3S!&5U/S;DO3S;!}V$Fg02[YS;!$T{%i2n1A!us$nQ8|!s:%g02\HS;HQ;HO4S;IQ1Fg02\aS;J!sJ+Q;Hg02]S!$Dw'g02^1S;KO4S;LO4S;MQ2Gg02^O!sW+!sZ%_B!s4%O2!s9$Lg02_o!s9%!sP'K!$kP$!v+$!$='%g02`QO4O8S;N!v`2Q1NQ;7O1S;O!v9+PO3!sL3;O!vf1!sS,Q!vf&!#Hg&!#8c$R!vs4T!vs2SO3S;TO3S;UO3g02aGS;!$xp$!x'&-!z#%FS;W!#<~'!$gv+p-0Q8}!w'&X!t}%O1Q8z!tm$!$@Y%S;YQ8|!s8%!sj+;XO4S;ZQ90Q;YQ;ZQ91!sH&;XQ9!tN/!w9%bBO4O4!v1'O1O4S;[Q1LQ!$h+$1LO2S;\Q;PQ;UQ;VQ10!$i+'!sq'!u>&]!#?I'!$j6,!s-'8}Q8}O4S;^!vY%!uC&0Q;!'+c%S;_!uC$0Q!so-;^O4S;`!uC$_Q;`!uC$!sH$;^!uC-!t4/92!s4'O1!uP'!t?%O4Q;O!uM$0Q;O!''9&;Tf0O;O;O!#4k$gfGQ!'+q,!y+%!y;&BQ;CO3S;a!s7&3WQ;B!$Hg%;CO2S;bO2Q;D!#=6'1O1!~3/f0!}~+F!t3/!&:G%!st$;BO!&:5&!~+-c!sw9!tm%!$rB'3WQ;O!t^'QO2O2Q!zF%d!#3H,FS;e!$lS$Q1U!#3|2!{k-f0Q!|8$!sc02!u,/!'^l%Q!sv+95!v-$bO2!s~9!sW'!t|-f0!ts&!t30!#G-+U!v5&9=!t%'S;fO2S;gO3S;h!#Be%1B!#BY+!#G4%qO2S;iQ99Q;i!$cD$;j!#C,$k!#G;D!'[/&Q;gQ;k!&yC8!'\l0Q3e!x+$i!#GqJqQ:!$kT&:qO2O<S;lQ;fQ;j!t=9!$lp0Q9>!t=&;l!$l5-BO<!#]Z%;8Q;:Q!#ER$9EQ9GQ!$f<$!#G0&f2f0O2S;m!#HG2m!#G+2mO2S;nQ;m!#<B-m!#G+/n!#HR4f3!'X='!#8U'!$gCJ1{O3S;o!#G+%p!#F{&p!$eV6{!#GT'q!sN'q!sN,9O!sC&r!sb6!$eL'S;s!sb'!s/+!sW4!$f3+!#qk-zO!$eV+S;t!sd't!t=4IQ;oO!$fcA9LQ4y!#rV5!s$9!}>$!#Ix88!$el-6f3!#J2+!#J,~!#J,?4;Q4DO3S;u!#IzNu!#G$+52O!$e%~!$e%54DQ2AQ4;!#HT`2DQ4?!sl,!tAG!#WU-!ujs!'WeB;Q2AQ!'$7FBQ4H!$fqG!sf955!tWB~!&XV1!t6C!&fQJ2@Q!&ZN-S;v!$dv{B012S!#5TA!#6z-4Q!#Lq,4QO3O2Q5:!$dr,!sB%6!$eL/2!$eL,6f2!$eL/!'Q7,>!#MB$!#N2+5O2!sl&f;!$e`&1@Q4PQ1D!t1$2O2Q5!&US&1Bf5!$eQE!$eKU!s+$S!'9F%>Q2kf[O2S;wQ!&hJ,;w!s1$f5!$zk%AQ1>f5f!u5$BO2f3f5f[!#vq$d!#N[$f6fX!$e[0i2o2z!%@l$oi2p2H!s2%!+A8$j!#Nq$!#Nk$!#Ne$!s+$JO4Q;h!#Nk&U!#@eEf0!#JO2;O2S;x!#JO3U!#JO,S;yO3S;z!#A=1!t6+!#CL${!xD$!#<`$xQ1L!#L5-;yO3Q4!ve$<!tL/!$i'$LO3!z<&!#j&,!$6ueA!%F-&LO2!|^+|!}`C!#ga9;|!#g7-!'6N83!'Ld%!}^E!$%{'!|]&1L!#ja-L!#fL,f!#UT:;f0Q4S!#qI1XO2O2f1f?!#jq+!&yN+!#Q13!xZ&V!#P'/fS!'MM$!&oN-1!$A`%!&oK$0000S;}!sI$mQ1FQ;{O1e!#GxC1U!#Gq,e!#J,%9=Q;OQ2b!u-$!&'X+;bQ!$mX$!#K+'O6!'UH'Q;cO3g02c2!sH$!&[f$3d!#Kf&g02cOQ;!%~^$;ag02d4!sq%!st+4O6!#ML,E!st$dZ!s6'CQ;DO4O6O2Q1NQ;6!+&t$!th%O5!$G=7RO!$G=/S;~!sY,!s+$i!s24!s++012iQ!$'L%J!$nB-!$DS/M!$nB/!#gj$!$;~,T!s_0!$;e-U!$n{0:HQ!$-B-_!s^%!$-1+a!$nu%!s4%b!$+|,!s:'!%LS%<!s7+d!$,v,g02e8!$,I+<0Q8cQ8dQ:fQ:g!$+q<p!&\o$<1Q!$+J%1Q!~m1!%GJE!~mE!#u]%!'lL%<!~s'!#=0H:n!$%O52DO3!$%L-!#qtU0Q2Z!'LK-!#{l'!yu-1!$%o$6z!$%c1!#ql3fR!~0$!$Bh'!$%K1<1O2S<3Q1;eQ!$%?,!s8$!$$s9!#~d%:C!#~d@!xI2!#rp%Q6rf1!tR+5z!$&o-pO2!&Bz/!sD$!$Qg`<3!$QFP;RO!$Q<2!$jC'!ugCp,2NFQ:sQ2a!#Z,2!#5L$!#<'&<4!#W9+!xF$8w!#75$B!}L&c!$zH&w!sa'O!y5$5!yD%EQ1_Q8wQ<4O1g02eZ!t/0Q;FQ!#d?&!xs$nQ;IQ1FQ;JQ;MQ2GQ!#bS,!ta&!#=-,TO3Q!#a/$!#`2/!#``'!#_R$;\!#\{/!#\y+!#XX-;BO3S<!'C?%Q1BQ;i!#WqN!#V,%!#vr':q!#UQ1!s7$!#?F%iQ:q!#UF,:q!#UF/i!#UF+;9!#U8'!}''!#u7=0O3!#Ta+!$Eo5!$&~D!#QUz}Q2D!$69,NO!'}OR6O6!#sjI!tcAEQ2AQ!#684!#Km$!$D8SB!+H[4!#qC34L!#ZI$!#Gv$@f4!#px&!#6=$3Q:~!#61+Bf2!#p=G!+I0,AQ9T!#q9-1Q9TO3!#AO$f1f2f5O7!#B&&!#HN+O4Q<5!#HHA!#c/%!}+'!#Gg%!#Ge3!%U7/!&yr'!#Aa$S<6Q!#BH-<6O1S<7eQ<7e!#b~$!#?~&2O3O6!sc$g02gd!'$=,6O2Q:u!#B;-!#@'Qn0112`!'jy$01!'js'!sJ%`ODOD!'u#%!%0tA!sn:e!sn'Q5lQ2\Q7gO2g02hBQ7ff8!&w'$!#8d47lO4eODi2q3sfA!si$qi2r4sf!'u4%ri2s3sfE!s3$s!#C<+5cQ!&`s$!v[-!u5%s!s+$h!u;-hi2t2CR!s2$ti2u4BYT'!s4$ui2v2R!s^%vi2w2BS!s2$w!s+%Q1S!'nv$A!s+$B!s+$!+e_/i2x2I!+N&$!+w8$2f0!#9R%2o").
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


(* [comment removed for export] *)
Lemma ashsafe_stdout : forall wpos l, 0x67d448 <= wpos -> 0 <= l -> ashsafe [(0xd5ab8 + 40, 0xd5ab8 + 48); (wpos, wpos + l)].
Proof. intros wpos l H1 H2. unfold ashsafe; cbn [disjoint_from]. repeat split; lia. Qed.
Lemma appW_stdout : forall wpos l, wpos + l <= 0x67d848 -> appW [(0xd5ab8 + 40, 0xd5ab8 + 48); (wpos, wpos + l)].
Proof. intros wpos l H. apply appW_cons; [left; cbn; unfold KLOW; lia|]. apply appW_cons; [left; cbn; unfold KLOW; lia|]. apply appW_nil. Qed.
Lemma RBstdout_facts : r_lo RBstdout = 0x67d448 /\ r_hi RBstdout = 0x67d848 /\ r_rlo RBstdout = 0x67d440 /\ r_rhi RBstdout = 0x67d880.   (* [comment removed for export] *)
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
  change bsegs with bsegs in *.
  pose proof SSP as SSP0.
  destruct SSP as [GOT GUARD]. change bsegs with bsegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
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
    transport_after_call bsegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then 802264 else 799156) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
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
    pose proof (rw_cells_transport bsegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport bsegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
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
    apply (rw_cells_split_CB bsegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (rw_cells_app bsegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
    cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite firstn_all2 in BUFb by (rewrite length_skipn; lia).
    destruct (so_lbf_nl so) eqn:LBF.
    2: { (* [comment removed for export] *)
      apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      eapply evtF_mono.
      { eapply (fwx_fit_plain RNG ra sp gp tp t0 t1 t2 s0 s1 a0) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
          (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn (length buf) bufbytes) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x67d448) (SHI2 := 0x67d848) (RLO2 := 0x67d440) (RHI2 := 0x67d880);
          [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity | try lia .. ];
          first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
        | apply ashsafe_stdout; lia | apply appW_stdout; lia | solve_rng | lia ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      assert (GOT2 : rw_cells bsegs m2 860272 [C8 (Z_to_bv 64 6802808)]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells bsegs m2 6802808 [C8 canary]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells bsegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      { (* [comment removed for export] *)
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells bsegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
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
    2: { (* [comment removed for export] *)
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      apply implAM_retb. apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
      pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48); (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
      pose proof (wmono_refl bsegs m) as WM.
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
        { eapply (fwx_tail RNG) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x67d448) (SHI2 := 0x67d848) (RLO2 := 0x67d440) (RHI2 := 0x67d880);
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
        destruct SSP0 as [GOTm GUARDm]. change bsegs with bsegs in GOTm, GUARDm. unfold got_ssp, ssp_guard in GOTm, GUARDm.
        assert (GOT2 : rw_cells bsegs m2 860272 [C8 (Z_to_bv 64 6802808)]).
        { eapply (rw_cells_transport bsegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (GUARD2 : rw_cells bsegs m2 6802808 [C8 canary]).
        { eapply (rw_cells_transport bsegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (BUFa2 : rw_cells bsegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { unfold boxed in BUFam. eapply (rw_cells_transport bsegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        { (* [comment removed for export] *)
          unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
          exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
          split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
          split; [exact FL104|].
          split.
          { assert (J : rw_cells bsegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
            { cbn [app]. apply (proj2 (rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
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
      { eapply (fwx_tail RNG) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x67d448) (SHI2 := 0x67d848) (RLO2 := 0x67d440) (RHI2 := 0x67d880);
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
      destruct SSP0 as [GOTm GUARDm]. change bsegs with bsegs in GOTm, GUARDm. unfold got_ssp, ssp_guard in GOTm, GUARDm.
      assert (GOT2 : rw_cells bsegs m2 860272 [C8 (Z_to_bv 64 6802808)]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells bsegs m2 6802808 [C8 canary]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells bsegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { unfold boxed in BUFam. eapply (rw_cells_transport bsegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      { (* [comment removed for export] *)
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells bsegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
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
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xc3c7c) fc None m1 (seg_rom bsegs) /\
        rw_cells bsegs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\
        munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\
        stk bsegs m1 lo (bv_unsigned sp + -64)).
    { pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
      pose proof (wmono_refl bsegs m) as WM.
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
    transport_after_call bsegs m m1 MU1 WM1.
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    do 5 step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
    { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
    rewrite <- LFI.
    rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
    replace (Z_to_bv 64 (if so_first so then 802264 else 799156) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at bsegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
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
    assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport bsegs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
    assert (BUF2 : rw_cells bsegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport bsegs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
    assert (SRC2 : bytes_at bsegs m2 S (zb bs)).
    { eapply (bytes_at_transport bsegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    rewrite (ret_pc_even 801940) by (cbn; lia).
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
    (* [comment removed for export] *)
    assert (HS2e : S2 = S + Z.of_nat (length bs) - k).
    { destruct HS2c as [E|(_ & _ & E)]; [exact E|]. exfalso.
      pose proof (shclean_app_blk _ _ _ _ _ SH1) as AB. unfold app_blk, KLOW, KHIGH, KEND in AB. clear - AB E IN1a IN1b. lia. }
    (* [comment removed for export] *)
    xport_env ENV MU1 WM1 as ENV1. xport_env ENV1 MU2 WM2 as ENV2.
    xport_reg RS1 MU1 WM1 as RS1a. xport_reg RS1a MU2 WM2 as RS1b. pose proof (rclean_shclean _ _ RS1b) as SH1b.
    xport_reg RB1 MU1 WM1 as RB1a. xport_reg RB1a MU2 WM2 as RB1b. pose proof (rclean_shclean _ _ RB1b) as SH2b. rewrite ER1, ER2, ER3, ER4 in SH2b.
    eapply evtF_mono.
    { eapply (fwx_tail RNG) with (lo := lo) (cap := 1024%nat) (src := zb (skipn (Z.to_nat i) bs)) (m0 := m2) (S := S2) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x67d448) (SHI2 := 0x67d848) (RLO2 := 0x67d440) (RHI2 := 0x67d880);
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
    assert (SRC3f : bytes_at bsegs m3 S (zb bs)).
    { eapply (bytes_at_transport bsegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. change bsegs with bsegs in GOT2, GUARD2. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (GOT3 : rw_cells bsegs m3 860272 [C8 (Z_to_bv 64 6802808)]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact GOT2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    assert (GUARD3 : rw_cells bsegs m3 6802808 [C8 canary]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact GUARD2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (6804552 + Z.of_nat (length bs - Z.to_nat i)) with (6804552 + k) by (clear - Hik Hk IR; lia). exact FC3. }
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
End CANSEC2.
