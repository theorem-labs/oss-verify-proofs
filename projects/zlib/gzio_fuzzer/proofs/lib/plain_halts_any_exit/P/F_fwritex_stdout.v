(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/F_fwritex_stdout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Prelim Stdio.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fwritex_stdout () := KReplay.lz_vm "#$CzI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u_25Logic2eq00C56Stdlib6ZArith6BinInt1Z6of_nat!sF<3sub!s}83and!s~>2le!ul>Z01!s`>tC!t?8notC4!s[&5Lists4List2In!t8@!vYH1!tA,!t%%7ListDef5skipn!v]=to!v]$99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit3Lib4Exec3ev!spe5Image5psegsC:!ss^1P@F_fwritex_stdout4Scan7scan_stK!|d@1!wq+9micromega;ZifyClasses7rew_iff!sMB5mkrel!x~88iff_refl!siEappK!|%;!zG=>pow_pos_nonneg!|1=pow!|184True!|2>:pow!t'&!vk<4list02I!uZ5:ZM!ue,!t#$!xP$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!}c@3!t6K2!z=A2!u{N1!wCB1I!sFA!w776VarMap1t!uH8!sD,!xG7!sD,!t$75Tauto8GFormula08I!vPC7!sQ'0C!su;5eK!#;-/!u^3uni!t\?4kind01!t|F4K!t|L1!y`>5PExpr!sI8!st13Op2!spG4!sIE!z0=!v=%!y]=6option!zS8!v?35!sJF3!umI5!x]<8B!sq&!sH6!|4-CZ!sT$Checker_sou!y:?bool!#@y-!sF81!t@A=!t@0!sR6!|&&4find!#;qc3Mem>bytes_at_bou!szb1P:Printf_lib2zb!#9$<add!#EL;6length!#;:76eq_!upc!#=n59zb_!tD>8!tD%_rI!{HC0!{jD!#BG;6firstnC!#Gt?7Z_to_bv!uw`4Spec6Prelim4znthC3!tB%7tactics<f_equal_help!t~;3map!xO<8ltb_spec!vP<8BoolSpec!#>^=3ltb!tM<nth!s_34Znat5Nat2Z8inj_succ!sJ>9i!#@i'!xd79False!z,$!sE77!vC&!sC23Nat3sub!#Hx6<!yz%_!#Gy@3max!t@9iff_sym!uI>7inj!#E+E6mkapp2!so+5!sn$8PeanoNa!u:,!t7=;!v~%b_!t{$!t;48ZifyInst@!#Mu$_!#JE$_eq!yI=max!yI7!#F$%or!#?NA!#<lF6!#9/H3!#;SD!#Py85!yI$!{8-!vw7!#5R4!s=,!yJ59n!yG4!s{67add_0_r!sh7:!#3_$_map!t/8!t'$!sD%ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_bytes!#:3g2wa!snh=!#:{'rea!#=Q25!v_$2le!#DF7!|=/;!#Nj%_rev!{z>6inj_le!}UC!xn5!yS&proj!#H:,!#8m1Forall!tz-!x2-=!sC%_f!s,$!sH76nth_InC!uy9t!uLDt!#<ar=split_at_znth!#:nk7z!#=^7!#M4,app!t<`6Common8PropExec5v!x@%!#=M>;bv_unsigne!#C<d4StepF!su'_!#>P%_add_r!t'iD!t'7!~|;5!~l$3Sem5alu64K!sN@5Instr5aluop01!wOp7alu!tw$!uzc8!w#$ast;sf_evt_step!#]-dFrame3mkR!ulqseg_romK!#e\C1!zbAD!xZ'obligation_1!x;Hinstr0:!v@d6MState2MS!tEA7Prelude4tree02!sSO1!#;&Y:fetch_word!#OGA2!t0Z8is_ecall!#Po<prod00I!wYM!#QC=!sr$1!~2A7DecodeC:d!s-$_any!|jm8sf_congTK!vNY>machine_result01I!#@LY!sn'state00!}Sp6v_addi!}/A9bv_!#8i%!{0Izext!syA:bv_extract!#bL=N!{uM6BvBase@le!#Cl$_to!{s$!#C+g3zxb!sohAzext!uo'!tw$!#;Vh@!#5q&lit_self!#L3;!#HV+!we?6!#<@F!x]+sext!zTp9b_add!s}d!~,0<sf_load_goal!#9+M6!sRHmsize!#>ma!t}0?sf_install!u,$I!#@kC4core00K!sOJ1!xKI9bvmap_se!wQn7s!#ru$!wLN5!sRG;branch_cond!uVK6bv_eqb!#9,t1!zyq!uQ&pc!#Z4<!u=g7ZBridgeBinr64!#J1'_lit!t&l6zr_lit!#WiD7!ub<6eqb_eq!#MZ+7!#Rg%9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!$#e$!us`4Spec5Stdio=after_last_nl!u6?@reflexive_proper!sS?:respectfu!sz@I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!veE<eq_R!sU=!t4,?eq!u_&!t`3!#\p+mi!#bs>in!#XtA3inj!#aA>7Inj_Z_Z!#^[?!tR6!#Y62!tu?8min_spec!#Xt7!#eU%!#k/%!z2_!#Ww5C!z:0_found!#>f<eqb_neq!#7JM8!#[{78eq_!}A$!#>`o8!#SQ%i!#8fS2!#Yo;4neg!#j4+4Bool!s'$=negb_true_iff!#fCE7!{N?Bsubr!|2&!~84!vV-3iff!sn5>!sn+_Prop@not_iff!#5-6Program6Basics4flip!sD=imp!#3@?F!u+/!#3sH@!sY1f!sS@5flip2!#4j?iff_flip!#7o$!t'-!s\?N!#4&'_partial_app!#8UNiff!#4o-!}k58!#i4%!#jr?8sub_diag!sh7A!#iW$!sn&comm!#i}=app!zb6>!zb$f!#rn$ff!#3ArF!#3A0app_non!#fF79!sC$il_l!tSs=!#?t-8".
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac ITree Nodes Decode SysStep SFModel MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require Import Printf_lib F_printf_iface Printf_stdio_iface F_fwritex_gen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import StoreFast.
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
      unfold zidle in *; transport_after_call psegs m mm MU WM end end.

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
  intros cs i Hi. unfold zlength in Hi.
  rewrite <- (firstn_skipn (Z.to_nat i) cs) at 1. f_equal.
  replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat by lia. rewrite <- skipn_skipn.
  unfold znth. destruct (Z.ltb_spec i 0); [lia|].
  rewrite <- (Nat.add_0_r (Z.to_nat i)) at 2. rewrite <- (nth_skipn _ cs 0 0%Z).
  destruct (skipn (Z.to_nat i) cs) as [|c rest] eqn:E.
  - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
  - reflexivity.
Qed.

Lemma unsigned_lit8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.

Section Scan.
  Variables (ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (wpos S l : Z) (bs : list Z).
  Variable POST : machine_state -> Prop.
  Hypothesis SRC : bytes_at psegs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.

  Definition scan_st (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x26708) fc None m (seg_rom psegs).

  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evt psegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x26720) fc None m (seg_rom psegs)).

  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evt psegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x26744) fc None m (seg_rom psegs)).

  Lemma scan_loop : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evt psegs POST (scan_st k a3).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fwritex_stdout ()) [] "#+jlp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000OQ!s-$10S11g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17!s2%8O1S19O1S1:O1S1;g003YS1<Q!t&$43S1=f2O!s2$SS1>p,1lf1O2S1?O3g0050S1@g005KS1Ag005gS1Bf2O2S1Cg006ES1Df2p,1lO!s;$Eg006aS1Fg007:S1G!t6%7QS1H!tv%7oS1I!u+$!t|&JO1S1KO1S1Lg008TS1M!s[%92S1NQ!tb&3O2O1p,2bsO3O3O1S1Og009RS1Pg00:\S1Qp,4POSTg00;iS1Rf4!s[$3S1SpB1000!s+/i202a3pB1120i211k!s1$1S1Ti221npB0122Q11Q1;Q!vK$Q1=g00=FS1UO1Q1?O3Q1EQ!tS$=eS1V!sL+Q!sG%!u+%4O2S1WO3!sD'BQ1WO3S1Xg00>LS1Y!s<$1!sE%O1Q11f0i231x!tO$3!s>-!v1%?!sQ&f1f0O3S1ZO1i241y!sU$4!s[%S1[!tU,1f0!sq'B!xT$?OS1\Q10!tG'!u%%=!sP0!s1-0g00@4S1]!sP%f0O1O2!t6'^Q1U!uJ$!sD%BO2S1_O<Q1W!s%$!s<%WO2O<f2O4Q!ul$@NS1`Q!x{$!xp+a!s6'I!s%-!sB&b!s,%cO1S1dO1S1eO2S1fQ1D!tH$aO2S1gQ1A!s4$eO2!s?%g00A6S1hQ1a!s<$S1iO2!xn/S1j!s['!si$kg00ASS1lg00AoS1m!s`%f1O3pB0!yG$52Ha!up$5S1nQ1kQ1l!si'!t'/!sF$op-0p-0!w~+BSS1pg00C3S1qg00C_S1rg00DKS1s!sI%E4S1t!s1&]!s-%F>S1u!v$%2S1vg00F\S1w!sC%GES1x!xT$O2S1yO3S1zQ!sC$Q1UO2S1{O3S1|g00GdS1}O2g00HPS1~Q1qO1O3S20g00I0S21!s8$g00IPS!{[$g00InS!xx%1O2S24f2Q!s5%2O2S25O4S26g00JLS27!z`$g00JjS28g00KNS29!s;'L9S2:g00LXS2;Q2;g00M8S2<g00MXS2=Q!sQ&Q2:Q!sG$Q!sB$N<S2>!tX%NgS2?!yv+2@g00OJS2Ag00P1S2B!sL%PTS2C!sL$!ym&2S2DQ!s9&I!s9+EO3S2FO4g00Q7S2GO7g00QWS2HQ2;O1Q28!t_:R9S2I!sB;]S2J!sB7f4O6S2KQ!u]9Q!uX$Q2Eg00SAS2LQ2DO4Q2GO7O7Q!t`+!t$95O6S2MO8S2NO8g00Sh!sM,<O2S2Og00TJf0f2Q1]g00U<S2Pg00U\S2QO2Q1<Q!s6$V<f0f2O2Q2QO3dg00Vh!w3%f1O3O4S2Ri264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|9$9i2:4__x!#39$:i2;4__p!sB%;i2<4__p!sB%<!|@/!#6,,>f0!zB%SO3Q1@f3Q1Df2f1O2O2f5!~'&2T!}5-9!s+$:!s+$;!s+$<f0Q1PQ!#8p'Q1Rf8f7O2O3!}x%f8O2f8!#9^$f5O6i2=7__arith!uK$=i2>7__sat12!s7$>i2?!s7&3!s7$?i2@3Hn0!s3$@i2A2NI!uN$Ai2B2Hk!s2$Bi2C2H!#9S$C!s+$!#6f$1Q10Q1T!ui$!#9e+Q1xf3O1!#9d2WG!u?$1mp,1Sg00X[S2U!#;_$1p,3SRCO5Q1@!uO%p,1SO2S2VQ1Ag00YhS2Wp,1S!#:l$ZES2XQ12Q13Q17O1S2YO1S2ZQ!sw+O2S2[O1O2Q!#6J%HQ19O1S2\O2S2]O2O2g00ZeS2^Q10Q2[!u@$@Q!t?$Q!t:+!#9,$Q!sW%!ui$2f0Q2XQ1!#=i%2S2_g00[AS2`!tI'6!so6Q2_O1S2a!ss+g00\[S2bg00]9S2cQ21Q2ZO1S2dO1S2eg00][S2fQ2dg00^=S2gQ2ZQ!#68%Q1M!s4$NQ1>!#=I%!uY$!#34%hf6O2S2iO1S2j!v3-3O3S2kO2Q2e!|V$ef0Q!t1$Q1pQ2Zg00^\S2lQ2Yg00_BS2m!s`$Q1>Q2hf7O2S2nO2O2Q1~!t{&oO3S2pO2O3i2D1o!vA$Dg00`PS2qQ2dQ2e!t0%O1S2rQ2rQ2k!t;%Q!t6$Q!t1'2i!t#$!sw%sQ1]!sc%!|,%Q2rO2Q2b!v'%`mS2tQ11!ux$1!sn%f0O2i2E1z!tP$ES2uQ1M!sD$j!#BZ%S2vO4S2w!ud$<!t+$!vp/f0O3Q2pO3i2F1l!sl$F!t@%Q!t;+2uQ2g!{J$!wL&2v!#3q$x!s{+f0!sk$!sf%g00aIS2yQ2iQ1B!xb$akS2zQ1D!s9'!#<w%2i!sD$bOS2{!sA'O3Q2{Q2n!sN%2PQ!s_%!wR%8O2S2|!#9Q%}!sl'|O2S2~!uU'!u,<!v8%!yS%2hf:O2S30O1S3!#E~&S32O3O4!wo1PQ11f1!#@2$blS33Q11Q!sY&Q1BO4n010!s#$20000!x;&O3f1!u,,9O2S34!up&!#EQ-xf<O1O1S35!#EX&!td$6!#EX'2WQ1=f<O1!{N,Q36O3S37Q!#Ed7!#Cr$!s9,[Q35!#D[0Q2Wf0!|E-38!sA%S39!t:&O1S3:O1Q!#EON^!uC&Q3:!s^'!sa+x!sa&39g00cHS3;f<!uM+!#F$&<O1O2O<O<Q36Q36!s?&36O2O<f8O4S3<Q37g00clS3=f=O1!#CT&!s3$O2S3>Q3!#3x%3?!y2'aO2S3@Q1fQ1jQ1nQ1oQ1`Q1aQ2\O2S3AQ!#Ed'2\!#Ed&Q2]!#ET13B!#Do&m!sb%!#E?+!uw$5S3C!#E9/!sh0!sF$D!#;w0!#C]$Q!#CS%Q26Q!#Bx%!#@b9!#?{AB!s+-DQ!#B_%!xQ,EO3Q2EO3S3FQ2LQ2@!#@G%!#@E+NO8Q2OQ2R!#>u$!#>i$!#>`$!uX$9!s+$:!s+$;!s+$!#>@1!{R$1>!yq/f!tJ$G!~$&!#>2E!}wQBO2S3H!#Pt-!}q1!tE%!}C$!#>u%BO2fB!|u$8f?O!u[%=!#>_$!#>T&G!#>e%4!s7$Gi2H!s7&5!s7$Hi2I5cstr!#>x$Ii2J4cstr!s4$J!#?4&K1H!vA$Kf0!ze+34O2S3IQ32!xc$!}S$]!s1'f0!#Ci%!s@'!u`1;O2S3JO1S3K!uc&!#7^$!~\'!s]:=O2S3LO1S3M!#58'N!s`$!w0B!#Dz$!vk0!#5N$!t%+>O2S3OO1S3P!#5`+!w5+i2L1E!xE$Lf!to?<O2S3QO1S3R!to&!|#$1O1O3g00dQ!y%E!sU'!t}8!un&!tk1g00e0!t`,!#@f%O1Q3N!su'f0O6Q1<!sC+Q3NO2!s1&!t@'2S3SO3Q!#B#%!sA%!uT$!v0&O3O2Q1!{;$10f0Q3S!#;f%2f0g00eMS3TQ2_Q3PO2S3Ug00ed!se1!tQ'3U!sc$!#90&0Q!s_%!vd+?O2S3VO1S3WO2S3XQ1U!#96&g00fES3Y!#Hi$Q2aQ!s2%3VO2S3Z!#@c$BO3S3[Q1Y!#7Y&<Q1!zv$=!#9=+0!#VY$fb!#:6%1=f!s>$!#DY$!t<%0!#X4$g00g?!s1$2!uh&!#X7&3\Q3!vG%1!tV&1>!sO&2i2M1m!sN$M!vD%S3]Q2a!sQ+f0!#Wn'3^Q!ue%_O2g00gbS3`!#9g&!#:M+g00hHS3a!#:U&=Q3]g00hhS3bQ2_!t&$]!ym$aO2S3cQ3WQ3_Q1\!se$!sn+N!#;+/=Q3^g00iOS3dQ3VQ3V!#:F&VO2O<OB!#YX&_O<f0O4Q3[!#>/2B!#<N$e!#>/&@O2S3f!#>/1BO!#>//fO3S3g!#>/Ke!s?/!#=l$!tD&hO!#=lUBO1Q3h!#=l=Q3;fB!u,+!#=g&B!#=g+fQ3f!vG'fO2O<f>O4Q3gQ3=fCO!#=_,C!uf%?Q3@g00j<S3i!zy'hfCO2S3j!xb$j^S3kQ1@!#=F%3j!#6=$!yn+3jO2S3lQ3j!}=%@Q1AQ3j!#B`%!sO%l!{`$!{i$!|/,hfDO2S3mO2!sJ$!tL+af0O2S3nO2Q!tG0n!tG3nO2S3oQ3n!tG/n!tG0o!tG7a!#S%$!vZ$!#@:,3AQ3BQ3CQ!#>~&!s%/!x3-!s%+pQ1qQ1rQ1s!s5$w!wq'!s%5U!y%%pO1S3qO1S3rO1S3sO1S3tO1S3uO2S3v!so03tO2S3w!s:1sO2S3x!s:1rO2S3y!s:1pO2S3zQ1t!s:$vQ1{O3S3!s'$|O3!s$%Q1}O2!u;3!tS+3wQ!sQ%!sM8!t#+3vO3S3}!s[,!tU0qO2S3~!so&!t@;!sc43~!sl'yQ3{!t}2!#`1&!s;&!#CZ'!x<$!#`0&k8S40!#9T$!#`'&5O2S41O4f!sR+!s=$4O2S42f3!s5&6O2S43O4O4!#DQAg00kVS44!#DV8!#^L7!#]E:8O6S45!#EJA!#`;$JO2S46Q2A!#EU&!s=%!uR$7!s4'bO2S48O3S49!#^q,I!#FgT49g00l:S4:!#FC-!u;99O6S4;!#`+0!#H&8!vRh:O6S4!u5C8Q2AQ3F!u{E!t29;O6S4=!t2G!v<+!uvG!xVA@Q4:Q!#f++!#lZ'4>O2S4?!t6&S4@!t5_g00laS4A!u8$?Q3EO3S4B!u@$F!#Ks3!u<V!za&!v4'S4C!suDI!vJ\E!t4+D!x8;<O6!uHb3E!t:$D!v<h7!v<$!sr'S4E!#iGB=O6O8!s$1!#PNFi2N4__x!#DF$Ni2O4__x!#DN$Oi2P4__x5!s4$Pi2Q4__x6!s4$Q!s+$!#Q-%i2R4__p!sj%Ri2S4__p!sj%Si2T4__p!sj%Ti2U4__p!sj%U!#</G3kQ1@f!#HI$1f3!#iG$5O2S4F!#=h,4FQ1BO2f7!#=\$!sZ$9!sZ&6!#Rg%2!#T/,4Gf3O2S4HO3S4I!sm$f:!sV,BO3S4J!#>>$AQ1B!#8B$K!#DA'f7!#D<,1>f4!t`%LO3S4M!sm&7!sm$!#gp'f7O2f?!sw&!sb%f7!#?j&f7f8O3fC!#|V4!s+D!#Tj0N!s+$O!s+$P!s+$Q!#U&-!s+$R!s+$S!s+$T!s+$Uf0g00mDS4NQ1DfL!$#u$!tx$>Q2hfLO2S4O!#Aj%DQ1BQ4O!u1+5!u^&D!#Ap+!wL$f7Q1=fNO1f5!sx%Q2af6f8f:f;f<fIp,2L1p,3LENOD!#UP,G!#U-&V!#U?%!zz%Vi2W!s7&!{,%Wi2X3z!#mU%Xi2Y3H!s3&Yi2Z3z!#n$%Zi2[3H!s3&[!#U{$!#Us0\2E!#V;$\!s+$L!s+%!#LL%L!x_$1!|~%!#S?<@O2S4P!#XI'Q1pQ!$#K&O3Q!#hQ%d!#Rp-f2O2S4Q!#@z$!#U+:AO2S4RO1S4S!#S?+S4TO2S4UO2!#T66U!#V&%2o!tE$Z!tH%!#^u%4V!t<%O1S4WQ4WQ4QQ4UQ1]Q2ZQ4V!#i\%4WO2Q2q!t%'lQ2YO1S4XQ4Xf2Q4T!#Nf&Z!sV'XO2!#S~$g00maS4YQ4SQ1UO!#Sv'1f3!uQ%f0!#UW,!#T,%!sa$1!uq'U!vy&!uh&O3S4Z!sU$!sD$!sr%f0!sb&EQ2b!wY,!w:$2f1O3S4[!w{/!tN,Q1Uf0!tL/F!#Lu&!tL'4[!#WD&4Zf0O6!s@%g00nAS4\!uO'!u<,g00nX!u#-!#Q#$O5O6Q4Sg00o6Q4SO1!#7D$!#mf&oO2O8Q!#YBB4[!#Y=,4U!#X}%e!zV%i2]4rest!s4$]i2^1c!s1$^!#To$n10112F0102012112E12Ff0O1!{D%i2_2l!{\%_!s]$Kf0O1i2`1bn200212`000010211000!s'$i2a2b!sZ%a!s+$`!u8'xQ2sO3e!#o00Q2wO3g00oZ!uV,!#no,5O6!#sD%2j!uz/!xd%4O3g0109!v9-!#pO%!s^$!tE%k!tE%O8g010WS4]!#x#%g011\S4^!#uM&2iO2O!vu+O4S4_g012d!#xV,!#tK+Q2i!sP'!#x\$!#V-28!#BJ$`!#V-&6O2S4a!#V-18!#V-/4aO3S4b!#V-J4`Q!#V-3!tD&c!#V-V8O1Q4c!#V-A8!u,+!#V-&8!#V-'4aQ4!#Z<&4aO2O<f4O4S4dQ4bQ3=f9!#V1-9!#<O$e!#V4$!#SC=!tV'!#k@2!#N8$5f1Q!#N^%O4S4f!#kUC!#DL9!$+lBDQ2LQ47!#BG'g!#C@-!#E1E!#lW,47Q!#lG$DO3S4h!sy+i!#l9O!v7,@f2Q1D!~-%S4j!#?s&!#@]%!yw-!#9B$k!#oH/!#l@/f0!#?k%>O2f!zu%;O!#jp$!#k5/!s+$!#<o%!s+$!#;q/Q2bQ10Q2_Q10g0147S4lQ4\Q1NQ2n!|o-2!#aR'2g014QS4mQ!sP%2j!sK,S4nQ2_!uK%2W!#Yp%2iO2S4o!#C0-pQ2aO2!#d<+4l!zv$Ag015<Q4nQ4pQ!#bN6Q4Y!#bI+2Wg015^Q2jQ4o!#b2EQ3dQ2i!~j$!#;2$iO2O<!#4n'!tm&!|:'!t{,qOB!#cR%3cO<Q!|00!{y+!#]\$34!#]R24O!#]R14O2S4rQ34!#]R-4!#]R-4r!#]R230O!#]KG!vF,!s%&!#Yh1!#\/&!#[|'!#Yh'3zQ1|O3S4sO3O3S4t!#ZS:xQ4s!#Z25S4u!#Z16Q42f2Q!#Yu&3Q11!#Hq$vO4S4w!~]C!#V0g7O6!#NUG!#x'-E!#Ry%x!#T@&6O2S4yO3S4z!#VTC!#ZqB!t>&!#S'+{O7S4|O7S4}!#Y:C!#UU_Q!#UB%!u['4y!#E+$!tT$~!#TY|4y!t4'50Q4;O7S51!#X|`D!u>$!#UX'52!#8,H!#XH%!#7y$S53!#U2/!#SjP!s+$N!s+$O!s+$P!#89%B012<!s+$R!}N<!#R&$5!#FE%0Q4H!~k&!#Rr'0!#Qf$54O2S55O2S56!#8<%!s3$7!#@#'f6!#4Y,58Q4LO3S59Q1@Q4Kf:O2S5!#Rb&5f6O3S5;!#7C$f5!#9b,6!$&i0!#QKW!#QE/f0Q1Df@!#Q'+4P!#Py/PO2!#n}%!sK%Q2af5f6f8f9f=!#PO%=!#:j,!#:d4V!s+$Z!s+$!#Oi5O4Q2[Q!$;?,O9!#E;%eQ4_!$9P%2sO2O3g016AS5<g016\!wk'!#U8&0O2S5=Q1D!$&R%!$Ur$9O1O1O1S5>O2O2S5?!x_$^S5@!#LO&5!z%$1G!#M6+O3Q5@f1O1!vp-3S5B!#N/%5BQ5A!s2%g017=Q11Q!su+p,3BYTO4Q5BQ2yQ!$6\%Q2zQ2}Q2~Q2{!s:'!$7@$!#9G&!$7@'30Q!$7y,!#9F$!uY&!$6<,!#}h&R!#QO,5C!$6:0S5D!x5%5DQ!uu%!$6C$3JQ!$696>!vF%E!#H$&<O2S5F!#H$1>!#H$/5FO3S5G!#H$J5E!#H$4!tD&H!#H$V>O1Q5H!#H$A>!u,+!#H$&>!#H$'5FQ5!#Q9&5FO2O<f:O4S5IQ5GQ3=f?!#H$-?!}o%J!#H$@!#Gw3!#Gl%!#<0+!#dv\!#lP+!sSB2L!$4b%5>O2S5K!#;P,!#6-8!yy,!~Y-!yJ&0!~;-!#F#G!wj$!$1b/JO2f4Q5Cg017_!zv1Q4mg018:S5LQ3R!#Ei%D!#B+&QO2S5M!#EY15L!xO$Dg018RQ3RQ5M!#E&I3QQ3Q!#Vq&QO2O<!#D]-!xe0!xV+!#D]%V!#D]2V!#D4'3ZQ3V!#DR-V!#DR-3Z!#DR2!#6Q$!#DRT!#C?,!#BpE!#@0e!#?PD!#>\D!#>/K7Q!$UY-S5N!#=|~!#=|156Q57Q59Q5:Q5;Q1Df5!#<WzF!#f\2FO2S5!#f\/5O!#<a$HO1!sU%!#<a-C!#<ahO5!#P2%!}^$!#\c;!sU$!#\]'!#9}'!$N+&|O2S5P!#9[%P!#37%S5QeQ5Qg0194!sN%34!#9b2;!#8D$R!#9b&9O2S5S!#9b1;!#9b0SO3S5T!#9bKR!#9b4!tD&U!#9bV;O1Q5U!#9bA;!u,+!#9b&;!#9b+SQ5S!#9b&SO2O<f7O4Q5TQ3!$I1%!#9_&<O!$1l'!#9\<!u0+!#O\1~Q1|!#O\%S5V!#O_+S5W!#[&7vO4S5X!#Z}Z!#:SE!#w7'!#Zz0!#JjVEQ2A!#[s+!sr,!#OD9i!#3xAhQ2L!#Ka+!#Ju$!#3qL!wI-!#EX&1O2S5YQ4!$6='f3f1!#t3,Q4H!|:%4Hf4O2!#3g3!#3U1f0Q2afA!|/$>!~U&5!~U-!#[|H1@Q3IQ1DQ34g01:RS5Z!$\f+O2O2e!},%!#kw%!s?$g01;cS5[!w<$!#j3$NQ34!#po1!~f+!#Y1$!#qI&2W!~O$!}o'!$Jo-3O3Q3<Q37Q!$Q%%3>!{NI!#B22!#bn,!yH@!#aO&2DO3!yS$!#Pe$hQ3E!#SW'!xaG!tV'!#4L$S!uZ$G!uZ-3!x+/f0!$M+$O2!wsU!#>q$6!t/$!$Oa,O3Q2b!tJ$WQ3J!#{D-1!x&3Q!w}/!$J#,!wx1Q!wx-f0!wj2!uj$Ef!$wm';O2S5\!$I<&!t;=K!t;:J!y5/5\!y$32bQ1;g01<@Q2lQ1:!#mO%!va%S5]O2S5^!sA&1>Q!$rr%!#Kf$_O2S5`O2!$g`&;f0!sk+Q5]!sV/=O2S5aO2S5bO2S5c!u^&`S5d!tQ%!s_/g01=SS5eQ1:Q5`O2S5f!#:z$gQ!sU7Q5_!sE%hQ5dQ1]Q1;Q5hO2Q5gg01>=Q5_Q5]O2O6!s\-!t'%^O2Q!t'%g01?ZS5i!sv$fO2O6g01A5S5jg01A]S5kQ5^Q5`O3S5lg01BI!s6&2!$LJ%;Q5lQ5hQ1;eO3g01C^S5m!$lf+g01E4p,2ra!tS2p,2spO2!vH$9!z,$2S5np,2gpp,2t!s'$0p,2t1p,2t2!wQ'H!%&a,I!s2@!$zq$JO1S5o!#T>$O1S5p!s1'!s$22S5q!t2%!xq'r!s5'4wposO2S5s!tS&!x?%t!ta'LO2S5uf<p,2a4p,2a5p,2a6p,2a7!sy+SO2S5v!sY'BO2S5w!s4%!y:%xQ5^p,2s6p,2s7p,2s8p,2s9p,3s10!s+$!v#$3p,2t4p,2t5p,2t6OOp,1F!v<C!$}~-!s5/6O1S5y!v%1S5zO1S5{O1S5|!s7%}!sB,~O2S60p,2fcQ2HQ1;O1S61!#w%%F?S62Q1QO1g01GTS63Q13Q18O1S6!#7D$!tQ5!wv2!u%15pO1S65!wr21S66!s957g01H7S68Q64Q67O2O3S69g01HjQ5kQ!tZ&JO1S6!vH%IQ4>O1S6!u9$<Q68Q!s?%!t'$2O3Q63Q!sQ+1KO1O1!sK-5!sK35oO1S6=!sI&6=O2O3O4S6>!sh$6O1S6?g01IVS6@g01JaS6AQ1;Q!s+@g01KN!w+&BQ2fQ1;!xe%2Q6BO4!s8+a5!s83t2O2!sp'!s`,s7!sN&O4S6C!s=+gpO2S6D!tN1!s\&Q5w!sZ&S6E!s9't!t'63s11!sP+F!$Fk$!t-&raO2S6G!u\7!tj,a7!u:0Q5r!u889!u8-H!ue,0O2S6I!u8:^!tf+J!s9'c!t'7t4!sO+KO4!u9$61!wh=!u2-!wX1Q5q!u288!u2-L!tD,!wD$M!u2:x!t$2uO2S6N!u263!u2+O!wC,Q5nO2S6P!u5>Q5v!t12s!xL90!u4+!tC,1!sQ,!ud4!zd54!w;8!zz'!v6%QO4O4!#5'7IQ!#48+O2S6R!#45$!#4,$Q!#4$%O7Q1]Q2cQ12Q64O1S6SO1S6TQ2fQ6SQ69O2S6U!#GS$6Tg01L;S6VQ1QQ6!uV$UO3d!sh$Pg01M=S6WO2S6XQ1!%'C$1M]S6YQ69O1Q6W!sR'cg01N]S6Zg01O=S6[Q1!tp$\O1S6]!tI$\g01OiS6^Q!sD$Q6>Q6?O4O2S6_!t\&]g01PIS6`!t,&_O3dg01Q:S6aQ1;!~m%RMS6bg01SUS6cQ6@!xG7CQ!~&,!}i'!#@Y3>O2S6dO2O2Q!}d&!}W,HQ!|Y,!|@&f!|o$eQ!|#%S6f!|&6LQ!{+;!#;0$>!t<%BO4Q6NQ!ze&6PQ!xb-!xC;O2i2b1!$4i$bQ5jQ!#@#%tO3Q5cf0O5!$9u%!t;'O1S6gQ6g!$20&3LO2S6hQ5b!#S/&;!#jy%6gO2S6i!#V,2?!#9M$j!#Eg&=O2S6k!#V,1?!#V,/6kO3S6l!#V,J6j!#V,4!tD&m!#V,V?O1Q6m!#V,A?!u,+!#V,&?!#V,'6kQ6k!s?&6kO2O<f;O4Q6lQ3=f@!#V,-@!#V,O!#M`1!#UQ-!#w6HF!#M`/!s='!#Mw$!#zM$!$v+$!%<h'6nQ2EO3!#N-O!#Si3!xV&f0Q4kO2Q2W!s3$f!$I7$!|V+2O2S6o!#NN2!#ST&fEp,1lp,1SO3!#NXR!$>-$1;Q4^Q6hO1S6pQ5cO3e!s=&!s5$!#HG$Q2^!sO&!{U'OO2S6qO1S6rQ1;!%6J0!#3<]?!#Tn$!#39%S6sQ6GQ!~kX?!~k>S6t!~nC!#M_%!#O/'T\Q6rg01V0Q13Q14!#Cc%uO1S6vQ63Q6vQ1BQ68!s/%!#DM$w!tR$!#O,$2c!#BF%xQ2cQ2dQ6xQ!$>^'f0!$>J+!u<%g01VXS6yQ2YQ1:g01WCS6z!s1&lS6{Q2Yg01XJS6|f0O1O4O3S6}O2S6~Q61i2c2bs!$BQ$300021112c00!t'+YJS70Q!%3003VO2S71O2S72O1S73O2S7!$Em&`S75!#T_%!#OL$6rO2S76!{1&!uM8!wQ&0O2S77!uX-!tq$!tk6!t;+E!#QE%6rQ75Q2^Q2e!s|3Q6qO2!vT/!%6w+!sP,!zo-VO!uJ$8!$BS,79!t=&DQ1]!t116r!sN/:O2Q!%7t,!vU3OO2O2S7;!$G5$2S7!$1n$!#~,$7<Q7:!|P%!%7X&!sl&7!%7;%7=O!%9-&!vd-f0!vE<!{M%!x,44PO2S7>O2O!x1$?!uS+!vj%73!zH&6xQ6eQ!sF+`Q1]Q6xQ74O2Q!z/'Q!z&$Q!y}$Q6|Q7=!yy%g01ZSQ72O1O6Q79f0!%%Y%K!w[&76O2g01[jQ6r!sJ$2WQ76!{w$g01]AQ76O1O6g01]bS7@!y^%g01^GS7A!|I$:Q6wO3S7BO3S7Cg01_2Q6rQ6v!s>$!vu%6xg01`I!ws'7C!$I=+dQ6}!uM$cS7DO5S7E!vM,7;!v8%F!#5:%6xQ7EQ7FQ6xeO3Q!#VV-!#3`0s!#@J@Q78O2Q!#II/!#3f@Q63Q!#Qh5!#V`7!s;-6;!#QM37G!s95HQ!#Q[$7HO2O3S7Ig01a`g01bLQ6W!#P`%!#QH-!sk$!sQ$J!sD36<!#Q<$wO5S7KQ6?!#8'3!v:=74!v29!#VK5!#HL$|O1S7LO1S7M!uD,NO2S7O!#7L8S7P!z{$!#HL&7IO2S7!%L:%6TQ!#HG%RO2Q7QO3dQ!#H7&Q6YQ7I!#H2-!#Gm&Q!#Gh'!ue$O4O2S7R!#Gh&Q6`!s^%7R!#Gc$c8!t0$!t_%!zK%!{;$78Q7BO3!zV+7D!}6&6bQ6Zg01dRS7SQ1;!~N$Z!$0e&S7TO2Q6^Q7SQ7Tg01e;g01ed!wo$;Q7Jf0!#<I[@!#<I07U!{;B!#6:+4P!#3Z$Q!#Ql;!#<{B@!#<{>7VO4O5!y1$!~p&R!#81&?O2S7WO3!xm'!sM$mO4!%'o&!vm$cQ7PO2S7Xf0g01fTQ7XO1O;!#:K%7!#BK$!#@-=!v$D77!ur27V!{1&!zW;!#:e'!#3Z\!#6N%1O2S7Y!#3e5S7Z!tQ>!#3h<!#^a14!sD4!#4$3!#cf$S7[!#3k-\!#3~2!s$3S7]!#46&]!#3c$^g01gfS7_g01hR!#466\!#^326u!#^S-!tP$!sF&13Q6;O1S7!%ap'4!#5v%S7aO1S7bQ68Q7`Q7b!tL%cO4S7d!#4p%!vZ&2P!#AC$iDS7e!w5$YQ5uO3S7f!#4T3!vD15z!uf5gO2S7h!s_6!#4}-iO2S7j!$:317k!#Vi<!#53+^O2S7l!#5317OO2Q7l!#533^!#53Ad!#53'm!#53/^O1Q7m!#53$j1S7n!zS$!|t$!|ES!{$&>O2S7o!|P:f0!#T>:!|O$4!wi%Q7f!#6V&OQ7AQ7`!s2$cO3O3!s?-WO3!vw-101Q7kg01kDS7p!si$NQ7gQ7iQ6?!y0$c!#QB%7gO2!s1'iO2O9O4Q7f!tI$]Q2P!#F>$q!v{&!y?&o!y?$!%AZ$P!sA0!um%!#DK'HO2O2!sS,!#M?jC!#7t/!wPH!ta+j!#F-$r!#7x^C!#YbD!x%$f1Q7hQ!{X3!#64:i2d3HnlpB112d!%C^%!vv94R!vv+S7sQ2QO3!#Vq&LO!$9^&1L!#t@&uO2S7tO3S7udS7vQ7u!#8m&!%21$!#_d%l[S7w!sZ&!vS2mO2S7x!vX%y!y%%z!tE$!#88$f1Q1L!#yE'PQ!sm+!w,$1LO2S7{!tu%!$ms$7y!tG+Q7wf0!sJ&|!sz/0Q7xg01m8S7}!s1%nTS7~Q7x!#\<2FO1O1S80!#\<&DO2S81!#\<1F!#\</81O3S82!#\<J80!#\<4!tD&3!#\<VFO1Q83!#\<AF!u,+!#\<&F!#\<'81Q8!s?'8!s;$fBO4Q82Q3=fG!#\<-G!#\<I!$fu24!$2a|!$f]+84!$>CF!$F-/!$2B@!swHg01odS85Q!#]s+aO2S86Q1:O3S8!tm'O7S8!$2aCQ11Q5?Q1@Q5YQ1Df1!%fU'!$1{+f0!}q,OO2fC!$+xT!}2$89!|q/7x!|E%8:!~`&!y[%@!|f,!$hy$8;!sF&<Q!$w7'8<!#HB%8=Q1Z!sX,!%VR$8>!sX$S8?!#fE%8?!sd&3f2O3S8@!$RL&20G!t4%f1n20!#5=&12!s-%!{[%!%K7&8!$S^$1Q8=!v5$M!s+$2S8B!v>-5OO2S8CQ1L!tv%D!}{&!s9$O3S8Ep,2FDfG!#4Q1!$Ar$GO2S8FO2S8!s0$H!#302I!}j%I!#30&!sL$J!#301I!#300JO3S8K!#30KI!#304!tD&L!#30VIO1Q8L!#30AI!u,+!#30&I!#30+JQ8J!#30&JO2O<fEO4Q8KQ3=fJ!#30-J!#hFL!$6}=!#33O84Q5NO7S8M!~7+8M!$<cH!tY'@Q!$[&%!%IW&!}?+f2!|C%N!$<>4f0!xm$OfL!#g`T!#:a%8G!x{&!$5U;!%+e'HO2S8OO1S8!%Vz&S8Q!%%V%0!%-9-!tc$!sT$R!$5j'S8S!$7'/;!#<Y-!tI>8F!$=421L!t:,8J!$6s2!su9!tv'Q1LQ!tW%S8TO3g020!t7%!{`%g021a!s0'2QS8!$}U'8U!v29I!$>G,!tn6!v&&IO2S8V!ty0S8W!t4$3gS8X!%,++1i2e1s!xL$eS8Yg024TS8Z!sG-!uX-O1S8[!u2'O4S8\g025;S8]Q8YQ!s4$61S8^!sd2!uV&6hS8_!sa&O3Q!ub&Q8Wf0O7Q8VQ8Vg027WS8`!va$VO2O9i2f5lemm!&/Y$ff0!$=V+5Z!w0%O!%:p-8a!tC+f0Q8V!#gB/0g028CS8bQ8PQ2_O2S8c!~{$!#4t,0!#4t0!sg'2Q4m!sN/Q8cO1S8d!tI/eQ8R!#5j,g028ZS8f!$WT%8OO2S8g!%Zv$8h!s_/i!s_&!#6%IeQ8iQ3`!sS'!s%-2W!#5k:!s1,!sJ$!s%$]Q11g0297!s7%g029ZQ2W!%^9%!#X~&!#9}%Q8dQ8h!#7/Q8cQ8h!$zu7g02:>S8j!sh'=Q8fg02:^S8kQ8PQ8g!$\yI8OQ8O!#7N&O!$\y0BO<!w,'!s-+4qOBQ8RQ8R!s['RO2S8lO<!#;;2J!{W%m!xD1!#8@%!y:/RO3S8n!x,Lm!#;04!t9&o!#;0VJO1Q8o!#;0AJ!u,+!#;0&J!#;0+!v'$8lO<fFO4Q8nQ3=fK!#;$-K!#;$,!%^8-KO2S8p!$`_1!s7$!vL%!{_&pO2S8qQ8p!$`j,8p!$`j-8q!$`j3OO!%WG$2;Af0!|C&r!t7+!s9&!se'f!sI+sf0!t4-!%^^$!sL'sQ2a!t3%S8tQ8ff!%e;%8u!v2$!%#PR!$V24}!$~h-!%^093u!~R%v!%$0HzO3S8wO!%Zw0!%\v:xQ!sQ%!%\vAwO3S8x!tz=8x!sY4xO3S8y!%^Z$8z!tW;w!uJ-!sP${!u%F!ut6{!ufA!%^D,8!v>$!$ZG&!%^12!sm+2!%'-5!%'4%3f4!%6_+f2!s2-!sI+!s8%f3Q41O4O4!%'Jp!%%rI!%&s$7O2S8}!#O<,!%]AVyQ4:Q!sl+!tLG!%$\'!%]Kt4;!tOA8}!%]0J!sl?3F!$rVM!tA%!%]?r48!#Tk'~!%-P`!$31$8!%'X$90!%\zP!wL:DQ4<!u]b4y!%ZJ/!$nlH53!u50S91!%ZXR!s+$!$nn4!%Z8/!s+$R!%YUL0f5!#9;+f3f5!#9:&f0f3!#:E&!sX$8Q!%Y,%Q1AQ4H!#:r$!%Y%%4KQ4MQ!%,l$<!sh+8f!&5\+58Q1>f7f8!$6h%!$p3@!$p9H!%X75!$p?$T!$p?&!%WH'hfTO2S92!s;$f7Q2a!%WU&VO1Q2a!sY%!$p@%:f;fQ!$dk%?!#Ob,!$p<4W!s+$X!s+$Y!s+$!%-1?XQ!#I<%g02;cS93!s6$!&#T11Q8aQ8RO3eQ8UQ8TO1g02<EQ8QQ8SfDO3O6O2i2g3SP!%W_$g!%C^%d!s+$K!s2-!s8+!%Lj$!#Z`$sQ6WO3Q!#fc9Q7z!sF$!sZ$!#f44{!sc%!#ey5|!s]/0Q7xQ!#\y,8:!s^%!zC&!#\n&8;!s=&FQ8<!#}z'94Q1FQ1ZO!t&'8>!sM$S9!&KC%Q95!sY$@!sY'g02=i!#\SC!&%:&9!$6R$1Q94!yK$!s+%3S97Q8D!t#$EO1!#z8=!#nDMGO2S98O2S99!#nJJ8H!#n5'S9:O4S9;!#n;S!tE$<!#n>B7j!#{`M!$Zz3!s;27aO!#x?29=!s95>!#{:%9>O2O3S9?g02>JS9@!$[&%6!#xh'K!sW%A!#z}+!sv$!#{E+!sA+!#z`$!$>b&!#Lj%!$>g%!$j'+S9BO4S9C!$0r/!vzUQ2Wf!$l4-2S9D!$'A<9EO4S9F!$`r<7LO1S9!$3k+2S9H!#{2E9?O2S9IO!#{21jO2Q9I!#{229?!#{2@!v2$O4O2S9JO!#{2,!s^$9J!su$!$Qw%!#{08!{xOHO2S9K!#wAZ8O!#w}&!|/&L!#wAI6e!wi<M!{u&!w?;!#Ur%!$Ql&9<Q!$<8'9BO3O3S9NQ9Dg02?6S9OQ1;Q9N!yC+!#u<%!}D$!yL-!sW&TS9PQ9<Q6v!sr$Q5i!ys06O5!#460!ya&!ty9!}pCI!}m6!s>6I!s%7c!}w'Q!~&,R!~7/SO!~J4T!s95U!~]'U!}I%VQ!~X/!$eT'1HQ!sd$!~K,!sA0S!sA-!~B$9RO1S9W!~S&9W!t'%XO4S9Y!$<B6!znC2WQ98!$QE+O2S9Z!zo09:!z6%!~>%[!$^,9!~6,S9\O2S9]!~9GVO2S9^!~929HO2Q9^!~94V!~9BY!~9+_!~90VO1Q9_!~9Z6e!$;'&9`!v+$L!$%WTQ2WfH!#6F0a!#6F=b!}[']!}[I9!}[-X!}[%cQ9ZQ!}V&c!}V49O2!x_/!sR$PQ99!yg$X!}Q$!y&1!}R5[!tp>!$8~BI!}X:!#<n7!s2$!}@%S9d!s,%e!|u/f!}03!s$3S9g!}@'g!|;%hQ7_g02@j!#<t+5y!$8k-!s{$!#<l51HQ!tK$!sA&!$8~-1IQ!tm%!tA%i!$9$%9i!tA%jO4S9k!}V&!|S'!$9$$2A\S9l!$-W%5rQ9DO3O1S9mQ60!#<76!t='5{!u^3nO2S9o!$8^19p!}?GhO2S9q!}?3]O2Q9q!}?4h!}?Bk!}?+r!}?0hO1Q9rO3dQ!$8Y=!#4_GK!z~/!#4\0!}V&!|T'!$8cI9!$H;&9]!$8c+9jO!$8c+9]!$8c69pQ7pQ9mQ9\Q5~Q9n!$8^%9j!#ei%5~O!$8^&9n!$8^%9mQ2PQ!$8T'!xk0aO3!&cm&P!sF6!#3V'J!#3V0s!s]+!$8c_2W!#@N-K!#3-0!#@UYp!#@U/!#6<XK!ud,S9tO2S9u!$9$J60Q!{z3!$9$<h4HendpB112h!$9%'!wF8I!wF/!}g%v!$79-!$8z%rO2S9w!#PI+9l!$7G$!#70%uO2S9xO2O1S9y!$7T/p,1lQ7}!s,%~!s,$!#o-1L!~S%z!#xk&JO2S9{!#o91L!#o9/9{O3S9|!#o9J9z!#o94!tD&}!#o9VLO1Q9}!#o9AL!u,+!#o9&L!w'$<O<Q9{Q9{!|\'{O2O<fHO4Q9|Q3=fM!#oA-MO!$7Mz!$6^D!$5`$86Q13Q1dO1O3S9~!#`WJ!#cu?E!$8=/!$+R+!#_<E!ud$Df0Q1iO!&6d/1!#]~%CQ1Df2!$6l2!$6r,!$m3$3LH!&4J$!$+XTO2O2S:!#YW+!{r$!{@$!{t&!%Ag$1S:1!|X/9xQ!|M1!{T$0!sP%2!$@q09tQ7}!s+$~Q9t!|@3M!zz$:3!|@'KO2S:4!|@2M!|@0:4O3S:5!|@K:3!|@5!tD&6!|@WMO1Q:6!|@BM!u,+!|@'M!|@+:4Q:4!s?&:4!|@$IO4Q:5Q3=fN!|@/N!|@E!#e:0!#qt1!#u=31!#s^%:7O!&Q24!#qq1!#qB&!s632Q4vO!#qRE!#kBa!#k4%!%rl'7!$w3,!#k?W84Q2MO!%NMdLQ!#3@5!$DW[5!%u:':8!#l-DLQ!$C@,!#l%Y;!yI1C!|x+f3!#=h,:9Q1>!'0D%!%O4$C!#kb$Df4!#4^%!%Xi'Wf!%Lj,S::!sM$Q::!#4g8!#k$B;!#jb$!%G2%Q1=fUO1!~z$Sf6f7fP!#5G$O8!#5BX;!#5B59t!#4h$<!#5:$5<!sH42WfL!#Cd/:=O1S:>!$EM'2P!sQ-M!sQ1?!#hi%100!&tP$PQ:=!#gy$:@!t9,:?O1S:A!#6<%!#g~%B:Q:=O1f0O4Q:@Q96Q97!#?p%2WfN!w>/Bf1O3S:CQ1F!xB%!sL$:BO3S:DO1!%-_+!%-W$!#E'+Q2WfO!u%1E!#EM1O!#EM-S:FQ!%-o4!#Ov$:G!#7p&OO2S:H!#7p1Q!#7p0HO3S:I!#7pKG!#7p4!tD&J!#7pVQO1Q:J!#7pAQ!u,+!#7p&Q!#7p+HQ:H!#7p&HO2O<fMO4Q:IQ3=fR!#7p-R!#A2d!#3R?BQ11Q6nQ53!%-i-!s=+47O3S:KQ6n!%-QI!wS+!y=/38!%-E$!y--0!#KU/!%-A%f0fW!&C=%!%-,V!#IF$:EO2Q1;e!s5'F!s5%S:L!%-,'!#f[2Q2WfP!{x/MO2!s\$!#N??!#\2$!#MRK!#wt$QO2S:NO2S:!{M$P!#MbaQ!u+/!t&$R!#Mb=S:Sp,1FQ60!$n\?`fQQ:M!u58PO2S:T!v<%!}|1R!|^%U!}|'!sP$V!}|2R!}|1VO3S:W!}|LU!}|5!tD&X!}|WRO1Q:X!}|BR!u,+!}|'R!}|,VQ:!&w'&:V!}|$NO4Q:WQ3=fS!}|/S!uf$!tj+20!%9J7!#?>891!$',H!&7W/D!~#'!&7Z%:Y!}v+!%f6Y!x4$38!&{}$2!#=s$<Q!&&@$>f2Q:9O!$%W-!%9G4S!#RV$=fUO1f2!&Bq/!%``'!t9%!$SHRg02B[S:Z!#B%UDQ2A!#B%+O6!#CkB!$T;,!#CA9!#BlH!'N=,!#BhJ!wO/f1Q38O3Q4!$Tn%Q8N!#B5/!$MD-:[!#B5%[f3O!%jf=!$UN%Qf2fN!wd'!$M#&0Q1NQ:TO1S:\!$Q9+Q:MO2S:]O1S:^O3S:_!y='YQ1BQ:TO2S:`!s4']O2S:aO3!''s?3\Q:\Q:`!$J7I:TQ:!&ZB&:TO2O<Q:^Q:a!seK]Q:]!se']!~4&!$F{$:]!$Fq1!s7$!uU%:aQ:]!$EX,:]!$Ff-:a!$Ff2!vL'QO2S:b!~g%!$H1-RO2S:cO2S:d!tA1cO!$H40!sK%eQ:c!tL/c!tL0e!tL+S:f!'#D/SO2S:gO2S:hQ!~6,!s%%!$Du:~O3Q:7!#OX%S:i!sP&5V!s/&:iQ5W!$B_=!&Fg$!#Og$O4!%vB%!&F_q!#MBA2L!&Qp0yQ!'?9+:jO!$>lF!#6Y$!sS+!$@/Y:j!$@/04{!$BIt!v'L4yQ:YO3S:k!uxH!#6#$!sS+!ux[k!&6YND!$C%<4E!$>yVQ!{Y/!|w/!&Vd$!#Q|,f!|M$!%&1%11f0Q:l!}%/l!}%%54O2!#3,11>f4Q:9O2S:m!se+2Q:m!se/m!}h-f2!#35+!s7&f3!$>h3!$>P7!#7X%Uf3f1f2f4!'DD&i2i2z!#Gm$ii2j2H!s2%ji2k2z!&,}$ki2l2H!s2%lO4Q:_!'>L%1NQ:NO1S:n!s4$F!&C2$!$b^'!&C;'O3O!'_A$!u+$!$eC;:n!$f%&:o!$cQ%:O!$cQ3Q!%{@/S:pO3S:qO3S:rg02C?S:s!$C\$i2m1A!us$mQ8Z!s:%g02CnS:tQ:tO4S:uQ1Fg02DGS:v!sJ+Q:tg02E9!$DM'g02EWS:wO4S:xO4S:yQ2Gg02F5!sW+!sZ%Fh!s4%O2!s9$xg02GU!s9%!sP'w!$j~$!v+$!$<Y%g02H7O4O8S:z!v`2!w$$cO1S:{!v9+|O3!sL3:{!vf1!sS,}!vf&!#Hg&!#8c$~!vs4R!vs1;0O3S;1O3S;2O!to$mS;3!so$!x'&-!z#%FS;4!#<~'!$gL+p-0Q8[!w'%;5!t}%O1Q8XQ11Q;4!zh%S;6Q8Z!s8%!sj+;5O4S;7Q8]Q;6Q;7Q8^!sH&;5Q!$go+!wm+IhO4O4!v1'O1O4S;8Q1LQ!$gZ$1LO2S;9Q:|Q;2Q;3Q1!'G8+!sq'!u>&:!#?I'!$id,!s-'8[Q8[O4S;;!vY%!uC&0Q;:!uC'<!uC$0Q!so-;;O4S;=!uC$<Q;=!uC$!sH$;;!uC-!t40_!s4'O1!uP'!t?%O4Q:{!uM$0Q:{!&py&;1f0O;O;O!#4k$ff!&rY/!y+%!y;&nQ:oO3S;>!s7&3TQ:n!$H=%:oO2S;?O2Q:p!#=6'1O1!~3/f0!}~+F!t3/!&$2%!st$:nO!&#x&!~+,;@!sw9!tm%!$qp'3TQ:{!t^'}O2O2Q!zF%A!#3H,FS;B!&eF%1U!#3|2!{k-f0Q!|8$!sc02!u,/!'LN%Q!sv+8b!v-$_O2!s~9!sW'!t|-f0!ts&!t30!#G-+U!v5&8j!t%'S;CO2S;DO3S;E!#Be%1B!#BY+!#CB%NO2S;FQ8fQ;F!$br$;GO2O2S;H!#G;D!'Hi&Q;DQ;H!&g'8!'JN0Q3!ur$;F!#G2JNQ:N!#G2&NO2O<S;IQ;CQ;G!t=9!$lF0Q8k!t=&;I!$kc-BO<!#]T%:dQ:fQ!#ER$8rQ8tQ!$ej$!#G0&f2f0O2S;J!#<@1;J!#G+1;JO2S;KQ;J!#<B,;J!#G+-;K!#HR4f3!'E}'!#8U'!$fqJ1{O3S;L!#G+$;M!sH&!s/+!$e+/!$d>&S;N!sN'N!sN,8|!sC&O!sb6!$dz'S;P!sb'!s/+!sW4!$ea+!#qe-zO!$e++S;Q!sd'Q!t=4vQ;LO!$f9A8yQ4t!#rP5!s$9!}>$!#Ix83!$eB-1f3!#J2+!#J,~!#J,?46Q4?O3S;R!#IzM!sS+O7Q4|O!$dW~!$dW54?Q2AQ46!#HT`2DQ4:!sl,!tAG!#WU-!ujs!$&eB6!uj$!&mwE=Q4C!$fGG!sf950!tWBy!&FA1!t6C!&T<J2@Q!&H9-S;S!$dL{B012S!#5TA!#6z-4L!#Lq,4LO3O2Q55!$dH,!sB%6!$dz/2!$dz,6f2!$dz/!'>w,>!#MB$!#N2+5O2!sl&f;!$e6&1@Q4KQ1D!t1$2O2Q5!+$C'Bf5!$e#E!$dyU!s+$S!'#-%>Q2hfYO2S;T!&V5-;T!s1$f5!$zA%AQ1>f5f!u5$BO2f3f5fY!#vk$a!#N[$f6fV!$e10i2n2z!%@;$ni2o2H!s2%o!#Nw$!#Nq$!#Nk$!#Ne$!s+$JO4Q;E!#Nk&U!#@eEf0!#JO2gO2S;U!#JO3S!#JO,S;VO3S;W!#A=1!t6+!#CL$X!xD$!#<`$UQ1L!#L5-;VO3Q4Nf!%0H'!tL&!$hY$LO3!z<&!#j&,!$6oeA!%EK&LO2!|^+Y!}`C!#ga9;Y!#g7-!&|683!':L%!}^E!$%u'!|]&!vM%!s3$!t~$!#fL+f!#UT:;f0Q4N!#qI1VO2O2f1f?!#jq+!&g9+!#Q13!xZ&T!#P'/fQ!';5$!&]9-1!$AZ%!&]6$0000S;Z!sI$lQ1FQ;XO1e!#GxC1U!#Gq,e!#J,%8jQ:{Q2_!u-$!%rF+;?Q!$m-$!#K+'O6!'C0'Q;@O3g02J!#P}$@O2O6Q3a!#Kf&g02K5Q:nO1O6Q;>g02KZ!sq%!st+4!'<3$!s;&q!st$L@!s6'oQ:pO4O6O2Q1NQ:b!'pV$!th%O5!$G77PO!$G7/S;[!sY,!s+$h!s24!s++012hQ!$'F%v!$mp-!$DM/y!$mp/!#gj$!$;x+:1!s_0!$;_,:2!$nQ09tQ!$-<,:<!s^%!$-'':!$m|$!s4'?!$+v,!s:'=!%Kz$;\!s7'A!$,p,g02L^!$,C+;\Q8AQ8BQ:CQ:D!$+k<p!&K6$;]Q!$+D%1Q!~m1!%FxE!~mE!#u]%D!#u]$;^!#A''!#=0F:K!$%I52DO3!$%F-!#qtU0Q2W!':3-!#{l'!yu-1!$%i$6o!$%]1!#ql3fP!~0$!$Bb'!$%E1;]O2S;_Q1;eQ!$%9,!s8$!$$m3!#~^%9o!#~^@!xC2!#rj%Q6if1!tL+5r!$&c-MO2!&1g/5!&1S^;_!$Q4P:~O!$Q&2!$is+!uaBp,2NFQ:PQ2^!#Yy2!#5@$!#;w'`!#W,+!x:$8U!#7%$B!sq&c!$yj%8U!sa'O!y%$5!#aj$EQ1_Q8UQ;`O1g02M@!t/0Q:rQ!#d3&!xg$mQ:uQ1FQ:vQ:yQ2GQ!#bG,!ta&!#<z,1O3Q!#`{$!#_~/!#`T'!#_F$;9!#\o/!#\m+!#XL-:nO3S;a!zo'BQ;F!#WeM!#Uy&!#vf+N!#vf2N!#Dk&Q;FQ:N!#jV-N!#U:/F!#U:+:e!#U+'!|w'!#u'=zO3!#TU+!$E]5!$&rD!#QIzxQ2D!$6#,MO!'k'R6O6!#s^I!tcAEQ2AQ!#6+4!#Ka$!$C~SB!+614!#q734G!+M?%!#Iy%4!#pl&!#61$3Q:[!#5}+Bf2!#p1G!+6^,AQ92!#q,-1Q92O3!#AC$f1f2f5O7!#Av&!#HB+O4Q;a!#H<A!#b{%!}+'!#G[%!#GY3!%TY/U!sT+0O3O3S;bQ!#B</bO1S;ceQ;ce!#br$!#?r&2O3O6!sc$g02Ng!&mt,6O2Q:R!#B/-!#?wQn0112`!'XU$01!'XO'!sJ%`OBOBOB!s2$!%0>A!sn:d!sn'Q5eQ2YQ72O2g02OEQ71f6!&e-$!#8^-7PO3eOBi2p3sfE!sc$p!#Bg+5]Q!&O'$!v:-!tl%!+UA$g!tr-gi2q2C!zo%qi2r4BYT'!s4$ri2s2R!'e%$si2t2BS!s2$!+Uv$tQ1S!'\1$A!s+$B!s+$!+Rl/i2u2I!+;7$u!x_%f0O!#7w$2o").
Qed.
End Scan.

Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof.
  intros e k. apply ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells psegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at psegs m A p.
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
  assert (BUFB : bytes_at psegs m RSTDOUT_BUF (to_bytes buf)).
  { eapply CB_prefix_bytes_at; [exact BUF|]. rewrite LTB. exact BUFP. }
  unfold zlength in *. unfold file_cells in FC.

  unfold OUT_stdout. destruct (Z.ltb_spec0 OUT_MAX (zlength bs)) as [BIG|SMALL]; [apply implM_unr|]. unfold OUT_MAX, zlength in SMALL.
  unfold stdout_fwritex, stdout_towrite.
  apply (implM_updso psegs get_so set_so). rewrite <- ESO, ACT.
  apply (implM_rdso psegs get_so). rewrite GS.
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
    transport_after_call psegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then 158992 else 158584) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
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
    pose proof (rw_cells_transport psegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport psegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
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
    apply (rw_cells_split_CB psegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (F_fwritex.rw_cells_app psegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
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
      assert (GOT2 : rw_cells psegs m2 186200 [C8 (Z_to_bv 64 388408)]).
      { eapply (rw_cells_transport psegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells psegs m2 388408 [C8 canary]).
      { eapply (rw_cells_transport psegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells psegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport psegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells psegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app psegs _ _ [_] _)); split; [exact BUFa2|].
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
    pose proof BUFa as BUFam. change (rw_cells psegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)]) with (boxed (rw_cells psegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)])) in BUFam.
    destruct (0 <? after_last_nl bs) eqn:CI.
    2: {
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      apply implM_retb. apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
      pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48); (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
      pose proof (wmono_refl psegs m) as WM.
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
        assert (GOT2 : rw_cells psegs m2 186200 [C8 (Z_to_bv 64 388408)]).
        { eapply (rw_cells_transport psegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (GUARD2 : rw_cells psegs m2 388408 [C8 canary]).
        { eapply (rw_cells_transport psegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (BUFa2 : rw_cells psegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { unfold boxed in BUFam. eapply (rw_cells_transport psegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        {
          unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
          exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
          split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
          split; [exact FL104|].
          split.
          { assert (J : rw_cells psegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
            { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app psegs _ _ [_] _)); split; [exact BUFa2|].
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
      assert (GOT2 : rw_cells psegs m2 186200 [C8 (Z_to_bv 64 388408)]).
      { eapply (rw_cells_transport psegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells psegs m2 388408 [C8 canary]).
      { eapply (rw_cells_transport psegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells psegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { unfold boxed in BUFam. eapply (rw_cells_transport psegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells psegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app psegs _ _ [_] _)); split; [exact BUFa2|].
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
    eapply (implM_evt psegs) with (P := fun ms1 => exists (k : Z) (a3x : word) (j8 : list byte) (m1 : mem),
        0 <= k < Z.of_nat (length bs) /\ i = Z.of_nat (length bs) - k /\
        ms1 = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf)))
                (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3x a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + Z.of_nat (length bs)))
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x26744) fc None m1 (seg_rom psegs) /\
        rw_cells psegs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\
        munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono psegs m m1 /\ mem_inv psegs m1 /\
        stk psegs m1 lo (bv_unsigned sp + -64)).
    { pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
      pose proof (wmono_refl psegs m) as WM.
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
    transport_after_call psegs m m1 MU1 WM1.
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    do 5 step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
    { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
    rewrite <- LFI.
    rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
    replace (Z_to_bv 64 (if so_first so then 158992 else 158584) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at psegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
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
    assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport psegs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
    assert (BUF2 : rw_cells psegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport psegs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
    assert (SRC2 : bytes_at psegs m2 S (zb bs)).
    { eapply (bytes_at_transport psegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    rewrite (ret_pc_even 157532) by (cbn; lia).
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
    assert (SRCk : bytes_at psegs m2 S2 (zb (skipn (Z.to_nat i) bs))).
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
    assert (SRC3f : bytes_at psegs m3 S (zb bs)).
    { eapply (bytes_at_transport psegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (GOT3 : rw_cells psegs m3 186200 [C8 (Z_to_bv 64 388408)]).
    { eapply (rw_cells_transport psegs _ m2 m3); [exact GOT2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    assert (GUARD3 : rw_cells psegs m3 388408 [C8 canary]).
    { eapply (rw_cells_transport psegs _ m2 m3); [exact GUARD2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (389536 + Z.of_nat (length bs - Z.to_nat i)) with (389536 + k) by (clear - Hik Hk IR; lia). exact FC3. }
      split; [exact FL104|].
      split.
      { assert (J : rw_cells psegs m3 RSTDOUT_BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat i) bs)); CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes)] ++ [])) by exact DST3.
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat with 1024%nat in J
          by (rewrite zb_length, length_skipn; clear - Hik Hk IR CMP' LZ; lia).
        exact J. }
      split. { rewrite <- (zb_length (skipn (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
      unfold zlength. rewrite length_skipn. clear - CMP' LZ Hik IR Hk; lia. }
    split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
Qed.
