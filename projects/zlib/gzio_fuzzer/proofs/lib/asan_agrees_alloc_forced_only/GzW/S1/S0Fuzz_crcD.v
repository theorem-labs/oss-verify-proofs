(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz_crcD.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 36 of its 228 lines of code are new or changed and 35 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzW/S1/S0Fuzz_crcD.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.S1 Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac
  FuzzLib FuzzZ FuzzCk FuzzMem S0FuzzBase S0Fuzz_code FuzzCrcLib S0Fuzz_crcA S0Fuzz_crcB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.S1 Require Import LiaFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.S1.cks Require Import CkTables CkModel CkMathCrc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S0Fuzz_crcD () := KReplay.lz_vm "#%+AC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only8PropExec4getrK!t}D!v:>1Z!v3/!t}-4True01C!t'@4BvWf!sIA7Z_to_bvC:!upg3GzW2S1:S0FuzzBase4CTAB!w783and00C56Stdlib6ZArith6BinInt1Z2le!v5@1!s`>t!uDqFuzzCrcLib;mulhu_range!t2{7MAGIC2!zd9!xe%0!y%29Datatypes4list01I4!v:&9micromega:ZM!s1';!vO%!u&$!{t4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!sm<6option02!wn<8B!up&C!z_@CZ!sT$Checker_soundK!#7[:1!xe=bool!|;?!sF$1!tZA=!tZ0C!{U<4find!|:@!#4`<3div!sC=mul!us:x01I!#:Pg6CatSim6msteps00!#52h5WorldJSrc_zlib_!sc-_repro1M?loaded_segments!#<ormkstC<!#7Om;!#:y$_crcD3GFX4CRCD2BK!u/r6regupd!#;H?3K!#<E;1K!y,w2!#DaH6bv_eqb!v0r5v_lui!|4<6shiftl!#@{@9bv_signed!wusv_addiI!#5pB!#E7r8step!v6$:!{Jwode7W_1cbcc!t/}F!t/&!yr:?!s<2>!z&$!sE+8is_ecall!to}D!to%!#Jr=N00!z7A;bv_un!z9&!sP@5!|K$C!~876eq_ind!sB88!sB%_r!|/=modulo!z?r9!z?$add!z@~!z@$d0!z@~!t/~!t/$D!t/&!#=y;su!#6,r7!#4@$w!s}r:!x^+w!x_~!x_$4!x_~!x_$4!x_~!x_$!t/q5FuzzZ4sx32!#:\tslli!~yx!t#$!y@~1cbd8!y@~!y@$8!y@~!y@$8!~y=pow!#B$tadd!#?pwadd!x[~!x[$!#?p~!t/~!t/$!x[%c!x[=!v^s!#3:$5zv_eq!#9Wtmulhu!#9Ww!t$%!y`~1cbe!#?8~!t/~!t/$D!t/&!#8Wtr!#8Wzr!#8W~!x@%!#>q~!t/~!t/$!x@%4!#R?Ar!va~!va$!#<:~!t/~!t/$!va%8!#;utmul!#;uwmul!x>~!x>$!#;u~!t/~!t/$!x>%c!#]bw1!#<Vu6zv!xAt7WalkTac@getr_!#aL$s_hit!#raA2!#j4<prod!#j4>!sF$1!#jTA2!#ltC!w$w7z!#R5$!}Di7SeqExec9!vz$zero!x%xA!x%0miss!t5p!#z=/agic20_div!wDz!#=]s!t%%8zv!#C{u!}M,!#H#x!v/$l!v/x<!{P&w_sub!t-v;!t-&!t,z6zv!#hes7FuzzLib6lkeeps!#9nxrcA2KB!u-x:!u-%_upd!t-x;!t-&ref!#9zp<RefMemcpyLib?not_in_regs_dec!#v\~!#v\$9blks_calc!$6w9x0!#N$yrcB2BH!#Ha<of_nat!sF=to!sF@Bdiv_le_upper_b!$$t$!$#r>!$1//3!$'5C5Psatz!#=A=3na!$'}8!tB;2!tBK6!tBA2!tBN!$0eF!$-|E5C!#Dun<!#Du$_trans!#>tw>step_beq_ft_p!#H4}W_1cbf!#X[~!t/~!t/$D!t/&!#Nap4c_eq!#`9<eqb!#w073no!~P=7eqb_neq!{9F7!$6LH1!#5j75False!#5mq!#b'&c_!u78!$4W+3!zk~!zk$!#[-~!t/~!t/$D!t/~!t/$!vA%!#Zf~!t/~!t/$D!t/~!t/$!vA%!#Xi~!t/~!t/$D!t/~!t/$W_1cc0!#8d~!t/~!t/$D!t/~!t/$!vA%!#4:~!t/~!t/$!vA%4!$,Quuipc!$,Qx!t$$!xB~1cc0!#6;~!t/~!t/$D!t/~!t/$!vA%!#6;~!t/~!t/$D!t/~!t/$!vA$1!#6;~!t/~!t/$D!t/~!t/$!vA%!#6;~!t/~!t/$D!t/~!t/$!vA%!#4:~!t/~!t/$D!t/~!t/$!vA%!#4:~!t/~!t/$D!t/~!t/$!vA$2!#4:~!t/~!t/$D!t/~!t/$!vA%!#4:~!t/~!t/$D!t/~!t/$!vA%!#4:~!t/~!t/$!vA%!$+Kr8!#pT%!z\q!$uV-BTAB!#\W77f_equal!$gy5;ZifyClasses;rew_iff_re!$gJ>ax!snB5mkrel!$V;8!t,%f!tYC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#hU?0!t6?@!#lL$_!#l3$!#aB>8max_spe!#n^9or!t789SatDivModCZ_div_nonneg!s,&!#k/J4!#ip=3Pol!#j]G6!#j]D4!sIE3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section GFX.
Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.

Section CRCD.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (byte_at RSEGS m).

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Lemma rng32_64 : forall x, 0 <= x < two32 -> 0 <= x < two64.
  Proof. intros. lia. Qed.
  Ltac crc_rng := first [ assumption | apply crc_byte_range; crc_rng | apply crc_bytes_range; crc_rng
                         | apply rng32_64; crc_rng | lia ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  Ltac lwu_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lwu with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres ].


  Lemma al_step : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 13 = Z_to_bv 64 (a + 1) ->
    getr regs 15 = Z_to_bv 64 1 -> getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a < adr0 + len0 -> 2 <= n < two64 ->
    exists r, msteps RSEGS (mkst regs (0x1cf78 : word) m rom) (mkst r (0x1cfb0 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 1) /\ getr r 13 = Z_to_bv 64 (a + 1 + 1)
      /\ getr r 15 = Z_to_bv 64 1 /\ getr r 12 = Z_to_bv 64 (n - 1) /\ getr r 14 = Z_to_bv 64 (crc_byte c (BA a))
      /\ getr r 16 = Z_to_bv 64 ((a + 1) mod 4)
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R13 R15 R12 R14 Hc Ha Hn.
    destruct (rd1 m adr0 len0 Hrd a Ha) as (b & Hb & Eb).
    eexists. split.
    - lbu_pl F_1cb90 D_1cb90 Hb Eb.
      stepz F_1cb94 D_1cb94.
      stepz F_1cb98 D_1cb98. stepz F_1cb9c D_1cb9c. stepz F_1cba0 D_1cba0. stepz F_1cba4 D_1cba4.
      lwu_ctab F_1cba8 D_1cba8 (Z.land (Z.lxor (BA a) c) 255).
      stepz F_1cbac D_1cbac.
      stepi F_1cbb0 D_1cbb0; znorm. rewrite (zv_srli c 8) by crc_rng.
      stepz F_1cbb4 D_1cbb4.
      stepz F_1cbb8 D_1cbb8.
      change (Z.lxor (Z.shiftr c 8) (ctab (Z.land (Z.lxor (BA a) c) 255))) with (crc_byte c (BA a)).
      stepb_ft F_1cbbc D_1cbbc ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
      stepz F_1cbc0 D_1cbc0. rewrite land_3_mod.
      stepz F_1cbc4 D_1cbc4.
      apply mst_refl.
    - post.
  Qed.

  Lemma al_loop : forall (k : nat) regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 13 = Z_to_bv 64 (a + 1) ->
    getr regs 15 = Z_to_bv 64 1 -> getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a -> a + Z.of_nat k <= adr0 + len0 -> Z.of_nat k + 1 <= n < two64 ->
    a mod 4 <> 0 -> align4 a = Z.of_nat k ->
    exists r, msteps RSEGS (mkst regs (0x1cf78 : word) m rom) (mkst r (0x1cfb4 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + Z.of_nat k)
      /\ getr r 12 = Z_to_bv 64 (n - Z.of_nat k)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a k))
      /\ lkeeps KB regs r.
  Proof.
    induction k as [|k IH]; intros regs c a n R10 R11 R13 R15 R12 R14 Hc Ha Hak Hn Hmod Hal.
    - exfalso. apply Hmod. apply (proj2 (align4_zero a)). exact Hal.
    - destruct (al_step regs c a n R10 R11 R13 R15 R12 R14 Hc ltac:(lia) ltac:(lia))
        as (r1 & M1 & S10 & S11 & S13 & S15 & S12 & S14 & S16 & K1).
      destruct (align4_cases a Hmod) as [[Ha1 Hz] | (Ha23 & Hnz & Hal')].
      +
        assert (k = 0%nat) by lia. subst k.
        eexists. split; [|split; [|split; [|split; [|split]]]].
        * eapply msteps_trans; [exact M1|].
          stepb_ft F_1cbc8 D_1cbc8 ltac:(rwR; rewrite Hz; rewrite zc_eq by lia; reflexivity).
          apply mst_refl.
        * gres. exact S10.
        * gres. rewrite S11. zbv.
        * gres. rewrite S12. zbv.
        * gres. rewrite S14. cbn [bl]. rewrite crc_bytes_cons, crc_bytes_nil. reflexivity.
        * solve_kb.
      + pose proof (Z.mod_pos_bound (a + 1) 4 ltac:(lia)) as Hm4.
        destruct (IH r1 (crc_byte c (BA a)) (a + 1) (n - 1) S10 S11 S13 S15 S12 S14 ltac:(crc_rng)
                    ltac:(lia) ltac:(lia) ltac:(lia) Hnz ltac:(lia)) as (r2 & M2 & T10 & T11 & T12 & T14 & K2).
        exists r2. split; [|split; [|split; [|split; [|split]]]].
        * eapply msteps_trans; [exact M1|].
          stepb_tk F_1cbc8 D_1cbc8 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
          exact M2.
        * exact T10.
        * rewrite T11. zbv.
        * rewrite T12. zbv.
        * rewrite T14. cbn [bl]. rewrite crc_bytes_cons. reflexivity.
        * solve_kb.
  Qed.

  Lemma al_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 23 <= n < two64 ->
    exists r, msteps RSEGS (mkst regs (0x1cf68 : word) m rom) (mkst r (0x1cfb4 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + align4 a)
      /\ getr r 12 = Z_to_bv 64 (n - align4 a)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat (align4 a))))
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R12 R14 Hc Ha Han Hn.
    pose proof (align4_range a) as Har. pose proof (Z.mod_pos_bound a 4 ltac:(lia)) as Hm4.
    destruct (Z.eq_dec (a mod 4) 0) as [Hz | Hnz].
    - pose proof (proj1 (align4_zero a) Hz) as Ha0'.
      eexists. split; [|split; [|split; [|split; [|split]]]].
      + stepz F_1cb80 D_1cb80. rewrite land_3_mod, Hz.
        stepb_tk F_1cb84 D_1cb84 ltac:(rewrite zc_eq by lia; reflexivity).
        apply mst_refl.
      + post.
      + post.
      + post.
      + gres. rewrite R14, Ha0'. cbn [Z.to_nat bl]. rewrite crc_bytes_nil. reflexivity.
      + solve_kb.
    - eapply (runs_trans RSEGS _ (fun r => mkst r (0x1cf78 : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 13 = Z_to_bv 64 (a + 1)
                         /\ getr r 15 = Z_to_bv 64 1 /\ getr r 12 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c
                         /\ lkeeps KB regs r)).
      { eexists. split.
        - stepz F_1cb80 D_1cb80. rewrite land_3_mod.
          stepb_ft F_1cb84 D_1cb84 ltac:(rewrite zc_eq by lia; apply Z.eqb_neq; lia).
          stepz F_1cb88 D_1cb88. stepz F_1cb8c D_1cb8c.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S13 & S15 & S12 & S14 & K1).
      destruct (al_loop (Z.to_nat (align4 a)) r1 c a n S10 S11 S13 S15 S12 S14 Hc Ha ltac:(lia) ltac:(lia) Hnz ltac:(lia))
        as (r2 & M2 & T10 & T11 & T12 & T14 & K2).
      exists r2. split; [exact M2|]. rewrite Z2Nat.id in T11, T12 by lia.
      repeat split; try assumption. solve_kb.
  Qed.


  Definition BK (regs r : bvmap 5 word) (c a n : Z) : Prop :=
    getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 12 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c
    /\ getr r 6 = Z_to_bv 64 (n / 20) /\ getr r 13 = Z_to_bv 64 (n / 20 * -20) /\ getr r 16 = Z_to_bv 64 1
    /\ getr r 15 = Z_to_bv 64 (-20) /\ lkeeps KB regs r.

  Lemma blks_calc : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c -> 0 <= n < two64 ->
    exists r, msteps RSEGS (mkst regs (0x1cfb4 : word) m rom) (mkst r (0x1cfd8 : word) m rom)
      /\ BK regs r c a n.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S0Fuzz_crcD ()) [] "#%/Sp%1p%2p%3p%4p%5p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7!s,%8O1S19O1S1:O1S1;O1S1<O2S1=g003LS1>Q!s%$g003jS1?Q1<g004DS1@f3g005XS1AQ!tC$6;S1B!t1$!tV$CO1S1Dg006YS1Eg0075S1FQ15Q1DO2dO3O2g007XS1GQ1;g008>O2S1HO3Q!t5$Q1@f4Q!t'$Q1BQ11!s~$O1S1IQ1EQ!sq&I!sq&Q!sl$f2O2S1J!si/5!si-!uw%1!uz+KO1S1LO1S1M!sy-M!sy$S1NO2Q!sr16!sr11!sr/OO1S1PO1S1Q!sr-Q!tm15O2O3g009[S1Rg00:6S1Sg00:RS1Tf4!v0$;0S1Uf4!u#-!s%~!s%p:O1!s$US1V!sKE!s$CS1WO2!v\%Lf5g00=0S1XQ!z5$>PS1Y!{$%>lS1Zg00?LS1[O1g00@8S1\Q!s3'XQ1>f1!sn$A6S1]Q1>!s?$ATg00B8S1^!s8'BcS1_g00CBS1`Q1`g00CbS1ag00DBS1bQ!sQ&Q1_Q!sG$Q!sB%fS1c!sB:EJS1d!tv%F5S1e!}-$TO2S1fg00FXS1gg00G?!s>$3O2S1hO4g00GbS1iO7Q!t#9Q!sz$Q1hg00HBS1jQ!t$&WO2S1kO4Q1iO7O7S1lg00HiS1mQ1`O1Q1lO8g00IK!s|,aO2S1ng00Imf0f2g00J_S1og00K9S1pg00KYS1qO2S1r!|C$pg00L9f0f2O2Q1qO3dg00L!uP&f1O3O4S1si204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123S1t!su$RQ1SQ1Tf0O2Q1Uf0!uW$O2!s?,1!s?%1!s?&pB1000pB1!sj$uf0f7f2O2i247__arith!t<$4i25;liafast_de!t`%5!~?$YQ1Z!yP$Q!yX,MDS1v!vL&!yT%Q!xz9!wtBfQ1g!wo'!#5Q$!#3u'2!s2~!s2oL!}V1wO1S1x!}l3yO1S1zO1!s$}S1{O2S1|!{O&!w>B|Q1jQ!{|-Q1nQ1s!zW%!zK%!zB%!ym+Q1{!yn$Q1{!yo&f0!yO'67!yO&!s7$6S1}!s]-X!s]&X!s]&eO4!sD+g00MbS1~g00N?S20f5!sV&WO2S2!{/%Q2!{0'g00N\Q1=!s%$Rg00O6S22g00PLS23g00RES24p,2fxf:Q1AQ1;!#;S0!x,/1!s%12Q1P!vl025!s/'6!s</7Q1EO3S28p,1mp,3romO5Q!tD'0!tD4!tA1!s{%S29O1S2!#9;,S2;!s~&<!s~/O3g00SYS2=f:f0f9f8f7O5O2i271r!~t$7g00U>S2>Q!s%:f9!#??0K!t=%?!t=&@!#=E$!#<qK!vc2!s2P!s%zOO1S2A!vf'B!vs,!s$qS2C!sEADO2S2!vs$F!w9,2AO1S2G!w4&HQ!#D0&VTS2I!v:$CO1S2JO1S2KO2S2LO3S2MQ!w_0!w;I!tn?S2NO1S2OO2S2PO3S2Q!y+-8O1S2R!tq&S!y#R!s%^2N!u#=!s$KS2TO2S2UO3S2V!vT-XO2S2WO3S2X!s<-~Q20f6!#3i+O2S2YO3S2Z!v,-KO1S2[!v,&\!sa+f6!x>$!wp$]O2S2^O2S2_O3S2`Q!vU03O1O2S2aO3S2b!tL,20Q2^Q2K!tE%cO3S2dg00W2S2eQ22Q23!#3M'9Q!#3f0S2f!sB'Q2dQ!#3'0S2gO3Q2=f9Q2df8f7f6O5S2hg00WMS2i!t#$!sf,1pQ1=g00XcS2j!uj$!up$!~p$!#IB%2?!#J6$2k!v5'T!#I_,T!sC&lO3S2mf9!#3k$2kg00YPS2ng00ZeS2og00[ES2pQ10!vU&qQ1AQ2q!{:'z!x/%r!t&&2qQ2r!t&&sO2Q1MO2O1O3n010!s#$20001g00[mS2t!#6g%27!th';Q27!sd&u!t0$7O1S2vO2S2w!#7R0gQ1og00]CQ1<O1S2xQ1m!s1$O2S2yg00]e!w1&3f9Q2u!sd,g00_=S2zQ2kQ2sg00`^Q1o!#D+$b?S2{Q2zO!#G|$c?O<g00d`S2|Q16f0O1Q16f1O1Q1RQ1?Q16f2O1f1f0!#N6%>g00e>S2}f3f2O2Q!s/$1O2O3S2~!#CK$!sN%Q2}f2f1!sI%2f0O2!sh&6f3O1!sA$3!sV%S30Q2~!sB&4O1!t$$!sB&g00ehf2!tO%f0n20!w-'12!s-%0i282b2pB0128i292b!#E`$9i2:1n!s1$:S31Q!uW43!#ED$8!s+$9!s+$:S32f0!|0$!#;g626O1S33!~4+34!}6%35Q2tQ28Q!x7$36!w4$>Q34O2!v&+Q1;Q35!v+$!s1$6O2O3dO4i2;1HpB212;!#R6&!tI$!t&$!yI&34!yI%37Q2wO3g00fLS38Q1<Q35Q1<!}N1Q2>f;Q2@Q2nQ2oQ2pQ!{9+!{+$!#R]$!zu&f0!#>`6Q!#=@=!t%%!um$9Q2HQ2LO3S3:!s<$PO3Q2SQ2UO3!s6$W!s-%!#5--8!#5--O3Q!#4j-8Q2]O2S3;!s@%SQ2a!sg/20Q3;!#4I%O3!#3f23<O3i2<1b!xa$<g00fhS3=!vp$!#:m%gFS3>!v2$IQ1yO1!u|$S3?!#Kb'!vh:!{c$35!vH03<O3!t8%Q!#4k%!sZ,:!vA,@!s^3!#57/Q!#52/G!#52,G!x`&AQ2lO3Q3@Q2>Q3@Q3AQ2tQ1@!s8$lO2Q!#4h$1LO1S3BQ1AQ3B!#D|0!#<d$!#?W/S3C!t9&3BQ3C!t9&D!vv%!#4w,101Q2tQ37!{?&E!yBP3@!y5'!y2K7!y2>7!y2&FO2S3G!y5;F!#:X&3H!y84Q2yg00gfS3I!#67&!vp$7!#68/i?S3J!w,$lQ3Dg00j`!#6;$Q2{Q3J!#66%lAO=Q31Q!#35:1Q!#3,-K!#3,%L!vl$5!vl&M!#3,&K!#3,2L!#3,+M!#3,%!#3$6K!#3$,K!x3&NQ3EO3Q!~{&L!{97Q2>f<!z`,O!wl$!yj%O!#<8-O3S3P!yx%!yp+!yO$O3O2S3QO2!#3ES!t;&LO3S3R!y+'S3S!y/C9!y/>9!y/&T!#3;<T!#3;<U!}|+!#31%@f;Q3PO2S3V!v[8!vN'f0Q!uy%Q3L!~w1!sy+S3WQ!#4/,!#\'$3XQ!s=1g00mbS3YQ1T!u@$!#468!tF%!#47$!t>;!#4713:!sQ3!#4&1mQ3:!t%$:!#AN$n?S3Z!xv$:Q2k!xh2!#AD%x!{8%[!#3F,[!z9&\!#3F;N!{X&]!#6@1!}H%oV!}E,:Q3N!}E/110S3^Q2kQ2kQ3\g012Q!}E-^!}E%142!}EA!#IB'9O1S3_O1S3`!}U,a!{S&b!t{$L!t{&c!}U'a!}U3b!}U,c!}U>a!}U-a!vB&dQ3]!}U,b!}U:Q2>f=!}X'!|@,eQ2@Q!wh&eQ2@!}R3[!}R+f!}RS!t&%!}D%g!}D'S3h!}G;:!}G>:!}G&i!}G=i!}G=j!}G22E!{u9!v'&f0Q!ud%Q3b!yt1!so3!|{&15SQ3>Q3YQ2D!y8$wO1S3kO2!s3$VO1O2O1!}:;e!#>K'!t;<!}:2S!sQ3!#>>=R!#>>,R!yG&lQ2lO3S3mQ3S!tQ$SQ3lg016kS3n!xx$S!}b&}Q10!#O}$3o!y$$o!uH$!{X$p!}e'oQ3p!t$&q!}e<d!{h&r!#3n1!}e$18A!}e,SQ3d!}e09ZS3sQ3l!}e$qg01;;!}e-s!}e&<\!#<+C!}U-t!}U&u!tk$b!tk&v!}U't!}U3u!}U,v!}U>t!}U-t!v2&wQ3r!}U,u!}U=Q2>f>!}X3!|Q,xQ2SQ!wf&x!}`&}Q!w^+!wV$!}`%y!}`P!t#%!}R%z!}R;;!}R>;!}R&{!}R={!}R=|!}R3P!|59!uu&f0Q!uV%Q3u!ya1|!}R7Q20Q2Og01>=!xz'3O1O1!zq$!#;^<xQ2S!}J%!t3<!}J2h!sQ3!#;^4h!t%$hQ2kg01>ZS3}!x:$h!|z%!s1%3l!|P<w!zc&~!#3+1!|P%?o!|P,hQ3w!|P0AGS40!#;7&lg01Bh!|P,40!|P&DI!#;7C1Q3_O1S4!#Il+42!|X%43!ts$u!ts%44!|X&42!|X243!|X+44!|X=!s}$!|X&42!|X%45Q3~!|X+43!|X@Q2>f?!|[;!{W+46Q2@Q!wO%!s2$!wO%46Q2SO2S47!|XM!sq%!|J7<!|J><!|J%48!|J<48!|J<49!|JI!u\'f0Q!uH%Q43!uI0!so5U!so@Q2P!#Yr%!soC!#;g&EjS4:Q2OQ2T!}+<!t+$!}+$!s|<g01FGQ1{!#Dh&!#kW[!s2~!s2L!$%Ie!s$cS4!#<9$>!#u9%!}_$3>!#u?&Q3>Q4;!zx%3d!$/K+!z|%{O2S4!s4'4;O2S4=!}U,<!}UD@!}UE>!y$:!}:;>!}:;=!}:>=!}:&?!}:=?!}:=@!#ZQ;!|=&4<O3S4A!u9;!#8n'4A!sZ$A!#8n$G`S4BQ1@Q4AQ!$3k$!s1$2k!#8n:4!#UY%4C!|J2!#8n$I7!#8n'4AQ45!#8n/JQS4DQ2kQ1N!tL%L2!#8n,D!#8n%MS!#B@B!#8f-E!#8f%F!tk$3!tk&G!#8f&E!#8f2F!#8f+G!#8f=E!#8f,E!#8f%HQ4C!z7,F!z7CQ2>fA!z:EI!x',J!s1$!wU%J!#Wu&M!uW&K!wc&JQ2@O2S4L!#9&MI!zn;>!#~K,4MO2S4N!zt2>!zt&OO2O3S4P!zw9O!zw=Q!#WL4@Q4KO2S4R!#7F8!u}&f0Q!u[%Q4F!z&1!sy3!~c:!vn-fA!tA$!#9D&!svB!uN$f=O2S4S!tqD<!syM!#3'+{!#3''S4T!t1=!#4B$!t%<!~h4!#4J'!yf%U!s1$TO3S4V!sm3!~v2!#O2-[!#O2,!#Xo%4W!#fJ$4V!t2$VQ4Wg01O4S4X!zS$V!#O/'!#JG'2v!#Nw+2v!sm&Y!#3];H!}p&Z!uc1@!#3]$PJ!#3]+VQ4H!#3]/QcS4[Q4WQ2kQ4Yg01SD!#3],[!#3]%Te!#Y^E2:O1S4\!#3e+]!}4&^!ts$F!ts&_!#3e&]!#3e2^!#3e+_!#3e=]!#3e,]!v:&`Q4Z!#3e+^!#3eEQ2>fB!#3hDa!y$'!~\3?!zG/O3S4bQ2\Q!xA&b!#Ob4!xA$O3O2S4c!#4+Ma!#4+:?!#~f/4!u|$e!#4+/?!#4+%fO2S4gO3S4h!#4/&S4i!#420f!#42<j!}D>>!}D1k!}D9!v8&f0Q!uq%Q4^!zg1!#ZQ:VFQ4M!yM&l!#Eh:eQ2\!~J%!s|@>Q4O!z&$!sg8!#4e%0!tm;i2=1z!st$=!#3@14P!sV3!~|13mQ4P!t6$PQ3l!#k7%4P!#q{'!#e?/3O1!#e7+!s7&!{H&m!~\<`!v@&n!#5A1Q2yQ!#oY,4PQ4`!~Z0VfS4o!tc$lQ4mg01XG!~Z-o!~Z&Yh!#?9C!~R-!#X0$S4q!ti$^!ti&r!~R'p!~R3q!~R,r!~R>p!~R-!#]_%4sQ4n!~R,q!~RIQ2>fC!~UC!}&;@!}&1t!#>,1@!}#&uO2S4vO3S4w!sx$!xa%wQ!#pd3!xa,!~w%x!~wD!sx&!}y$y!}y1u!#uY&4z!}|6{!#?04B!#oV$4|!|f9!u2&f0Q!tf%Q4q!yw1!sy+S4}!s|&3XQ!s2+!th%4:Q1T!{1,!}{;w!#Zk&!t3<!},3i!sQ3!#='1mQ4i!t%$i!#GU$[IS4~!wO$iQ4W!#D>%iQ3A!|f<s!z{%5!wV14!#Zk%\^!|h,iQ4s!|h0^6S51Q2kQ4WQ3Ag01_W!|h,51!|h&a8!|h12<!tF$q!tF&!#IV$>Q2;!|C22<!|C+52!|C=2;!|C,2;!|C$Q50!|@+2<!|@LQ2>fD!|C[A!#O==A!|@%53O2S54O!#O@'S55Q2@Q!ww%55Q2\!ww%55Q2HO2S56!|8A!se%!|&+53!#:};57!#G62v!v58!t_'f0Q!tK%!$#K2!so42L!so@Q54!#9e%!soC4z!so=!|B$!sg<g01bY!z`${O2Q4~Q4vQ2L!z:$co!#38'6!{q$y!vx$g01eIS58fCg01foS59g01gOQ16Q15O1S5:Q1<O2S5;g01goS5<Q!s9$!x#&4S5=Q59Q5;Q!s@,\Q4vO4!s=4@Q4t!s=82W!s=6!yz$!sT8P!s=6!z`$!sT8EO4Q1ZQ5;O1O3S5>O3S5?O3S5@O3S5AO3S5BO3O3O3S5C!so%!}p%g01hOO2S5DQ1oQ2xg01hoS5!#tT$LO2O2S5FO6!vl,\O2Q58fCQ5C!uz%Q!sa'Q!s\%4v!zQ$6O6Q52f0O6!}z%O7Q2tQ3X!#63+g01iQ!#6E06Q4|g01jlS5GfBO1!tE&hQ3P!sV$lDS5HfB!wR7g!wR9dO4Q!uq%Q3PQ2yO4O6Q4r!tf04lg01mkf>Q1!$Y-$tQ1uf0f@f;O2!$S4$!s+$5!tp%XQ4!#~@$g01oO!#CQ$f8O3!t{%!#Oq+kO3!#GV$58fA!tj7k!u%9<O4Q!wy%I!#3}$4k!w&4k!w&+4_!uB1BQ4SQ4<O2g020jf=Q1{!uM2?f:!uM1Q1}!v5%Rf:!w8&U!u0+@Q5!#W5%!tS4<!tS+!sY%4KO2Q5H!sY%4K!w4+G!tp1=!s5,!#fO$Q2U!t}$2F!#e}'!sy$3zQ2S!tT%>Q5A!|<%!tT32U!tT/3z!u/+!sY%@Q2P!sY4P!{>%J!v_%4!tm03nQ2PQ3p!t`$3`Q2O!#u6$!$_75Q!$_23!$^sJ3pO2!$[8'!$Za:SQ1T!sP$!$ZQ&!s+$6!z#'3g!ua+=Q5@!ua,!uN&3v!uN1ZQ2EQ2I!#~`$5K!uV$5;Q2DQ5KQ3k!#FI&:!s5%!vs$4!t8&R!t8+<Q5!#oA%!vs4E!wN+3c!~U62!t@%6[Q1TQ2KQ2]!t@,!s5$!t@+3VQ5Gf;!~\'39!#E8$5Hf;Q5>!}}-3M!t61nQ3?O1g028:!s0$O6Q36!sI1e!#?1&@Q2d!#_5&D!#IS$5LO2S5MQ!$rA$R!sP7I!sP&NO2S5O!#Mt%7O2S5PO3S5Q!s]34KO2S5R!sO&6O2S5SO3S5T!t-:Q!t-&UO2S5V!s]&8O2S5WO3S5X!s]32\O2S5YQ2_O3S5Z!sE4@O2S5[Q2cO3S5\!sE4SO2S5]!#@%%^!sE4HO2S5_!$0|$5`g029Tg02;0S5af9Q2dO3S5bO2S5cO2S5dO2S5eO2S5fO2S5gO2S5hO2!#Hg+9Q!w$%i!s6$?Q1<f0!w3$!#H=%5j!sR'HQ5j!y4$<Q1HO2Q5if5O6Q5MQ5Hf9!#;F6c!#6I+!#=@62_!#;}8Y!#8l'!#;a$kQ5L!yt'2eQ5QQ5h!u70!xg$l!u7/5W!u7,m!sR&5PQ5m!u7&5!zz$lf4O6Q5O!u7&kQ5N!t6/TQ5g!t6/!yN%n!t60P!t6,o!t6'SQ5o!t6'SO2Q5nf3O6Q5R!t6+!#7,+2eQ5XQ5f!uF0!z#$p!wW0!z2$9O2!t=,q!t='WQ5q!t='WO2Q5pf2O6Q5V!uM,U!t=/ZQ5e!#De&_!t3/3G!#D;'!su%2_O2Q5YQ58!sn%!wz$!#3i3_!#3i'2eQ5\Q5d!t+'c!t+0H!t+3cO2Q5[!t+,@Q2c!t+4c!t+0^Q5c!t+'a!t+/2a!t+3aO2Q5]!t+,SQ2a!t+4a!t+0`Q5b!#Gw/!t++L!t+3LO2Q5_!t+,HQ2LQ5DQ!#Bu$g02<LS5rQ!}J%b!uR'!s7'`!t]'!s7'Z!vz'!s7'X!{p%!s7,V!s7$W!s7,Q!#<h&!s7'M!#9c&!s7'F!te'!s7%f9!#8r$g02=l!s8$O2g02?MS5sQ2@Q5aQ1rO3S5tO7Q5sQ2H!s9'O7Q!s;+S!sN,u!s>+!sC'\!sX/!sE'O4!s$1Q2heO4O4i2>2HmpB212>i2?2H!$XV$?i2@3R14!s3$@i2A3R1!$Y/$Ai2B3R1!$Y0$Bi2C3R10!s3$C!s+$:i2D1a!s1$Di2E1c!s1$Ei2F4regs!s4$Fo").
Qed.

  Lemma blks_run2 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c -> 0 <= n < two64 -> 2 <= n / 20 ->
    exists r, msteps RSEGS (mkst regs (0x1cfb4 : word) m rom) (mkst r (0x1d014 : word) m rom)
      /\ BH r c 0 0 0 0 a
      /\ getr r 6 = Z_to_bv 64 (a + 20 * Z.of_nat (Z.to_nat (n / 20 - 1)))
      /\ getr r 13 = Z_to_bv 64 (n / 20 * -20) /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps KB regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S0Fuzz_crcD ()) [] "#'7%p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q!s%$g003jS1?Q1<g004DS1@f3g005XS1AQ!tC$6;S1B!t1$!tV$CO1S1Dg006YS1Eg0075S1FQ15Q1DO2dO3O2g007XS1GQ1;g008>O2S1HO3Q!t5$Q1@f4Q!t'$Q1BQ11!s~$O1S1IQ1EQ!sq&I!sq$S1JO2Q!so$f2O2S1K!sl/5!sl-!uz%1!u}+LO1S1MO1S1N!s|-N!to&Q!so16!so11!so/OO1S1PO1S1Q!so-Q!so+!tj$5O2O3g009[S1Rg00:6S1Sg00:RS1Tf4!v0$;0S1Uf4!t|-!s%~!s%p:O1!v&%VO1S1WO1S1X!s9%!s$~!s$-S1YO2O2Q1S!v['!wb&Zg00MbS1[f!x&+!z\$\O1S1]O2O2g02A7f9f8f7f6f5f4f3f2f1O9g02BcS1^Q1=!s%$Rg00O6S1_g00PLS1`g00RES1ap,2fxf:!y8$;!z%1!yA+!s/+1!s8-!yJ$b!u</c!uO5d!yj';Q1d!yj$Q1<ep,1mp,3romO5Q!tQ'0!tQ4!tN2cO1S1e!t$'f!t3,g!t3-g!t38!z{$SYS1hf:f0!vN%O5O2i201rpB0120O2Q!vL-Q1_Q1`!tj+;!tj'dQ1EO3S1i!u9Ag!sM&j!sM/S1kO3Q1hf;f0f:f9f8O5O2!tL%!tJ><Q!t<C!wz5!{M81!wz&l!wk3m!s,%n!s8,o!u6&p!u61qO3!y`$2C=S1rf0f;Q1T!s%+f:O7!u5$!#3}&0!#3},LO1S1s!s}&tO2S1u!#3b$g01EjS1vf:g00N?S1wQ1]g02DYS1xg02E9S1yg00mbS1zQ1[f9Q1]O2S1{!s~$3O1O2!u,$2!s$$3!tP<1!tS&|O1!tU&}O2S1~!tU%Q1wQ1{g00VTS20Q!|q$21!sy?N!sl%22O2S23!#6#%9!sV=D!sV&4O2Q1HO3S25g029TS26g02;0S27f<f0O3!u@&!s$$!zZ'f0!y28=!y24!yy&=f0f<f;f:O5O2!s^5>!yj;1Q!zr1!st%>f1f=f<f;O5!zg>@!s{2S28Q!yI&Q!yD$?!yD0>!yD0!x|&Q1vf>!wR$]Q1xQ1yQ!xc%=!xc%29!xcD!x>-29Q!x15!wq+=!s>'25Q26Q27f@!wD?!ua$28!ud+3!vH8Af4f@f?f>O5!xt05Q!xf+!s>2!y4&I!y4&:!#<b'@!ya45Q22!sE+?!sE6!sr&Q!sr&;!sS+AO2S2<!sV5t!sH'Q1[f?!w&&=!t$7}!sP,wQ2=Q!|&8!#@?-9O1S2>!tX&?!sd,!x,'S2@!sd>1Q1OO1S2AO1S2B!sl&C!sl+2!sg$DO3!x$&Bf5!x$1!#7t?D!{d4!zd/C!zd0B!zd;B!zd6A!v`&E!zdPE!zd9!wv'!z]+D!z]?!vc'7!z#:8Q!yq-CO2S2F!sH5!yt,B!xJ48Q!yf-DO2S2G!sH4!yf1B!v+&H!sr6!yf2H!yf98Q!yP$!y@48Q!xz$!xo-Ef8!xo5!sX-9!uu%!u&49!uk%!v'49!ud/EO2S2I!sH4!ud1C!ud&J!u<49!ud3J!ud99!ud:9!ud4Ff9!ud1!{S>H!{S@G!{S0F!{S;F!{S6E!ug&K!{SPK!{S:!v}&!{S+H!{SG;!{;/FO2S2L!vZ2<!xN&!s>6!xN,!z_5<!xK2F!ub&M!sP7!xK1M!xK9<!xK:<!xK4If<!xK3!sV-=!}\/G!t54=!uN/IO2S2N!sH4!uQ1G!uQ&O!sr6!uQ2O!uQ9=!uQ:=!uQ4Jf=!uQ/!zt>L!zt@K!zt0J!zt;J!zt6I!ue&P!ztPP!zt:N!zt2L!ztG?!zR&!w`3@!x&/L!w,4@!x#2J!u@&Q!sP7!x#1Q!x#9@!x#:@!x#4Mf@!x#1!sT-A!u,/MO2S2R!sv2A!u02K!u0&S!t`4A!u03S!u09A!u0:A!u04NfA!u0,!z/>P!z/@O!z/0N!z/;N!z/6M!uc&T!z/PT!z/:R!z/2P!z/GC!wh/!~F5D!we2N!u$&U!sP7!we1U!we9D!we:D!we4QfD!we/!sR-E!td2O!td&V!t<4E!td3V!td9E!td:E!td4RfE!td'!yI>T!yI@S!yI0R!yI;R!yI6Q!ua&W!yIPW!#L[>!#3''!yP+T!yPGG!wK/2W!vq4H!wA21[fR!u3$!wH9H!wH:H!wH4UfH!wH,!sP-I!t?5S!t?>I!t?:I!t?4VfI!t?%!x_>X!x_@W!x_0V!x_;V!x_6U!x_&X!x_PX!uj&S2Y!xb8U!xb4X!xbGK!w%%!s{11@fL!vj:L!vj4YfL!vj'!sN-M!sf:M!sf4ZfMO3!wP@\!wP@[!wP0Z!wP;Z!wP6Y!wP&Z!wPPZ!}1?Y!wM4\!wMGO!vM:P!vM4]fP!vM%!sL-Q!sL4^fQO3!vq>`!vq@_!vq0^!vq;^!vq6]!vq&[!vqP[!vq?]!vq4`!vqGS!v34afTO3g02EYf_Q1]f_Q1Eg00>PS2\g00>lS2]g00?LS2^O1g00@8S2_Q!s3&MDS2`Q1>!s3$A6S2a!s3'DfS2bg00B8S2c!s;'BcS2dg00CBS2eQ2eg00CbS2fg00EJS2g!#t\$F5S2hQ1>Q1TO2S2ig00HBS2jQ!s<&!vj$kO4g00GbS2lO7g00IKQ!t6&Q2fO2S2mg00Imf0f2g00J_S2ng00K9S2og00KYS2pO2S2qQ1?Q!s9$L9f0f2O2Q2pO3dg00Le!tR%f1O3O4S2ri214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1U!yC$]O2f0i247__arith!sD$4i257liafas!sU%5Q1EQ2\p-0!u{$1foS2sQ2^g02FES2tg02G1S2u!sD$2GZS2vO2S2wg02H9S2xg02HeS2yQ1>Q2wQ!sO'INS2zQ2zQ2vO1O1S2{O2!x^$ImS2|O!uf$]!x<$O3Q!xF,@XS2}Q1>f1O2S2~Q!xF,ATS30!w1,dQ!x7$Q!x2$DBS31!sB7Q2b!s=9g!t}$ig00FXS32g00G?S33!w?$3O2S34O4Q2lO7S35g02JYS36!sp7f3O6!xu$HiS37Q2eO1!tBA34Q32g02K=S38!tS$kQ34O3!t=&O8Q2mQ2r!xY%!xM%!xD%i264__x1!|l$6i274__p!s4%7!x'%!}d$SQ1Tf0O2f1O2Q1Sf1!~u%f!~0$pB1000pB1126!s+$7f0Q1UfaQ1YO2faf\O3!y<'8;!y<&_de!y~%8O5!t-$[!}g$O2f_O2g00N\!#5-:d!#5-?c!#5-/b!#5-:b!#5-5a!}B%3!#ha,S3:!#51+S3;!#54:3!#hg&S3<!#577aO2S3=!#5:1d!#5:8g00U>S3>Q!s%IfVQ2C!tY'TO2S3?O3S3@Q2?Q!s1%A!#e^,4O1S3!#eV%3C!sG&D!#f#08O1S3EO1S3F!sO&G!sO&H!sO-OO1S3!#i\%3J!tO'!v`$KO3S3L!sR-bO1S3M!sR&N!sR'B!#t}3!s%8!$+E$3O!#t|&!s$1S3PO2S3QO3S3RQ1t!#Dy/`!t_&!#E%$S3!v=$UO3S3VQ!u&,B!tP1!#vy3!tI=WO2S3XO3S3Y!tI-vQ3T!x`%ZO2S3[O3S3\Q!un6!t>:!s%%!wH%]!tI9!z[%^O3S3_!w--2Q2A!th%`!w3&a!tC-1!t44!s5/1Q!t;5S3!#~N'S3cO2S3dO3S3e!uc-zQ3Z!v|&fO2S3gO3S3h!tb-lO1S3i!t]&j!uz6!t2,O2S3kO3S3lQ!u/0!vLD1!vL$!s$<2S3mO3S3ng00W2S3o!#3Y1c!#u?23p!sB'Q3nQ!#{|13!#3v'Q3nfb!#3w/a!#{x0!sd$tO2S3r!#4&+a!#4&23S!#3x-sO1S3tO1S3uO2S3vO2S3wO2O3S3x!t&4}O2S3y!#47,!#YV&S3zO3S3{!sX32!sB$|!#4E%`O2S3}O3S3~!sO44O2S40!#zx$41!#4a%cQ3nO3S42O2S43O2S4!sM$5O2S46O2S47g02K`Q1`Q!vb,fV!#vY1S48Q3qfRg00WMS49Q1`Q48!sU/!$%>4!$+M+4:!$+M+4:!$65$4;!#8a/3qQ2ng00]CQ1<O1S4<Q37!s1$O2S4=g02M:!xM%1`!tl2g02N^!z}'s!$5X,s!t8&>!sC&2>!sC,2>!sC&?!sC$0Q1|O1S4@!#5:0!{#$!}W&4A!uF,B!so&4@Q4B!$-m$4;g02P?Q2nQ2og01hOS4CO2S4Dg02Q`g00fhS4E!wu$!xj$3SO2S4F!s7$!#D1$2SAS4Gf0Q1@fWQ2?O2O2Q4CO3i291bpB0129Q!si%2@!s^+Q4G!sx'9O2f0!sZ&!sU,!t%$TUS4H!zv0Q2o!sg%f0!sW/!$<d%R!t''Hf1!sz+g02U2S4I!z5$>f2f1O3O1S4J!#?7$Q!s@+1f0O3S4KO1!sm,!#?q$!t8%1000S4LQ4J!sF,3f2!sF0g02UK!tK%f0n20010!s#$12!s-%0i2:1y!u+$:i2;1x!s1$;!u7&4LpB112:!s+$;f0Q!#>c+!#Fg$Q1>!#EP&!#EN&Q!#E?+Q!#E:8!#DvA!#J=$ZO2Q32Q!#Di+4MQ!#DB%g02Ul!t#U34g02VPS4N!t2'!#4''4O!#D`&6!#Db<!#DZ$!s_$SQ1Z!x>$!wo&!sq+3g02W7!#DH'!#DN'f0Q1[fc!#9#$4Pf]O!s{%4!#D:%3i2<1H!s3$<Q4GQ4FQ2@O2g02WT!z--!#J|-!vJ$sQ2^Q2xQ!#JP%u!s+$zQ2{O1S4QO2!s?4v!zs%wO3O3Q2|!#JW82XmS4R!xo$!s+$!#Jc$2O2f2Q!#P7%O4f1!s2,!x_`34!xW$!#JM$7O2S4S!wT&!x_'!s};!y%,!sH;!#L79!#KE94O6!tyA4SQ!#Qw+YO2S4T!yO'!t{-!tB:5!u}D2jQ!sw-O8O8!zLCi2=4__x!#Gh$=!#L-0>Q1Sf0!#L%%Q1Zf!{P$UQ1Rf4Q1Uf3!u9&V!#Yi%SQ1Tf3O2Q4V!#LK,!{/2!s+$=!#L]+!s[$bO2S4WfbQ1[fb!{J&Xf2f\f]O6!{N/!#3;%!#383!y^%!y\,!#Q5WQ32Q!~#+!x6BO!w22!w+;!v7+!#8@,1U!}E,YO2O2f0!uZ-5O4O6Q1@fVQ2?O2f6!s4'1tO2f>O6g00d`S4YQ16f0O1Q16f1O1!#?m&6f2O1!#8H$!#3c$g00e>S4Z!#8$&Zf3f1O2O3S4[!#9#%!sN$Q4Z!#8k&Zf2f0!#\H$!sx$3O1!#9\$!#9%&\Q4[!sB&4O1!t$$!#8}'0ehf2!tO%!#9#:>2b!z/%>i2?2b!#S=$?i2@1n!s1$@S4]Q!uW44\!yL$>!s+$?!s+$@S4^f0!$PK$[mS4_Q1j!vz$7O1S4`O2S4a!#AJ%4:!#Gp$4bQ2n!ue$:!#6}&Q4Z!sH$a!ur$!s1$bO2O3dO!wX%<O@Q!#BJ$!#BG+4b!#SQ0!#Fs%2oQ1=g00XcS4cQ1!$7/&2B!#A%,!#@8$S4d!#Ac&T!#Ac,T!sC&eO3fV!#Q[$4dQ4_!xq%4eO2g00[ES4fQ10Q1MO1S4gQ1AQ4g!so,!s2$!so&hO2S4iO2O3n!wP'20001Q4_Q4;Q!vC%j!#D324=g00gfS4k!#Ct,!#DZ-g02YKS4l!tl$eQ4hg02Zl!#BU&0b?S4mQ4lO1O2g02\MO=Q4]Q!wt&!#E}3!#Cp-eO1S4nO1S4oO1S4p!#Cu+q!x0&r!u2$b!u2&s!x>'q!x>3r!x>,s!x>0Q!#H~%!y/%q!#G<,q!vT&tQ4jO3g00fLS4uQ1<Q4r!sY$!#Lm-Q3>fXQ2C!we&X!x>/O3S4vO2S4wQ4fQ!wi1O3O2S4xO2O3f0!y]8!#WjL!tN$3?O3S4y!#W_'4zQ!#WI%Q!#W$%Q3JQ3KO3Q3NQ3QO3!#UF/4X!#6q%{!~R$3JQ3X!sI0vQ4{fcO2S4|!sH%NQ3^O3Q3aQ3d!sP0zQ4|!ss$!sN%jQ3k!sN&mO3!#Ov24}!#GF-1<Q3?!w&?f0Q4xO2S4~O3Q4r!vW0!sqOf0!sfA9!sZ2W!w%+50!s^3!~V0Q!~Q%4?Q4eO3Q50Q3>Q50!s7$_Q1@!s2$eO2Q!}F<t!{:%51!y+_50!xw'!xtP3!$Ou%52!xt<52fbO2S53!xtD53!xtKQ4=Q!#3l+!vA$t!#3m/]nS54!vs%!#3m$_O!#3m$Q4mQ54!#3h%a0!#3h@1Q!#3P,55!}X%56!w<$r!w<&7!#3P%55!#3P156!#3P'57!#3P<!s}$!#3P%55!#3P$58Q51O3Q!#3K$56!zT7Q3>fY!y{,9Q2!yG+9Q4vO2Q!#33f!s~%!t1%:!y0'S5;!#3%HP!y3&<!y3=<fdO2S5=!y3E=!#3%K5>!~624w!v`8!vS&~O3Q56!vD0!sh,S5?!~{,!s2/!sw<f0!sv?!#3014z!sQ3!~{7!#8q$3!#>N,3!#>N%5@!#3=$4zQ3>!st$@!xt&4z!#3=91!#3=$58!{#&A!#5&1!|j24zQ58!|j0bQS5B!t7$!|j&d2!|j-B!|j&eS!#=TC1Q4oO1S5C!|r,!$ZD%5E!tq$6!tq&F!|r'D!|r3E!|r,F!|r>D!|r-!$m\$S5GQ5A!|r,E!|r:Q3>fZ!|u'!{r,HQ3!#=X%Q5H!|}j!s{%!t-%I!|o'S5J!|r@1[fd!|t&!$=n%5L!||=LfeO2S5M!||EM!||MN!||21@fY!v1$S5O!|59!v\%!}-$E!|61!sr+S5P!}--P!}-BHQ3!#=8$!sv<!}-25;!sQ3!}->F!}--F!yT&Q!#=E%;!tN$;Q5Q!x}';!}-BG!{;&R!#3$1!#:r2;Q5G!}-0g4S5S!t7$!}-&hU!}--S!}-&j6!#:rB!|~/!#EL%5U!ti$E!ti&V!|~'T!|~3U!|~,V!|~>T!|~-!#Jr%5WQ5R!|~,U!|~=Q3>f[!}%3!|%,XQ3G!w2'X!}1g!sx%!t'%Y!|{'S5Z!|~;e!|%$!|{&[!|{=[ffO2S5\!|{E\!|{M]!|{5Z!|{&^!|&9!vN%!|{$U!z11!sr+S5_!|{-_!|{BXQ3G!|{%!sv;!|{3J!sQ3!|{>!$}<,3!$}<%5`!|{$S5aQ5J!tQ$JQ5`!xr'J!|~&!#MG-]!#R2,]!sk&b!w$%!}H6W!{]&c!#3B1!}H3JQ5W!}H0kWS5d!tY$eQ5bg02m8!}H-d!}H&nY!#Q~F1Q4nO1S5eO1S5!#q5+5!$tz%5h!ty$U!ty&i!}X'g!}X3h!}X,i!}X>!$w[,5!$w[$S5jQ5c!}X,h!}X@Q3>f\!}[;!|^,kQ3J!wo'k!}c&!wo3O3O2S5l!}y\!t3%!#;h>f!}h/m!}h=mfgO2S5n!}hEn!}hMo!}h5[!}h&p!|o9!vS&f0Q!v4%Q5h!zX1!sy+S5q!}o-!s2'!uG+!$8P%O2!t6=!~#%!t-;!~#3Z!sQ3!~#>M!~#-M!yx&r!~#&sQ5Z!tQ$ZQ5rg030:S5tQ5jg00ZeS5uQ!#]@%\O1S5vQ1AQ5v!#z?0!$$0'!s%:4AO1S5w!|V,x!s1'!s$/S5y!tt&5vQ5y!tt&zO2Q1N!#35;j!}:&{!#5T1Q4=g031Q!#37+ZQ5!#{2/32kS5|Q5rQ5zg034L!#34,|!#34$35mO<!#=VA!~|-}!~|&~!th$h!th%60!~|'}!~|3~!~|+60!~|>}!~|-}!v4%61Q5{!~|,~!~|CQ3>f]!#3#B!#<\'62Q3NQ5tQ5hQ!xm%!xe+!wi$!$H0$!wZ$S63!#3/V!t0%3QO3S64!#3#2g!#3#,65!#3#;65fhO2S66!#3#C66!#3#K67!||,!xe,3QQ63!x5&3P!x523Q!x5,3!x57!sd$!ws+3Q!wsG^!wsM8Q3N!#3?$~!wMT8!wM,9!wM3h!wH&:!s-&;O2S6<O3S6=!wV9;fiO2S6>!wVE>!wVM?!#5T964!uf;!#`W/>!#5:$6@Q64!uh$4Q4>g01[IS6AQ1!s=$4>O2!s1&5`!#3o:61!~,&B!tC067Q4=g01\^!#3o'64Q61!#3o/7NS6C!tZ$>Q5`g038o!#3r+6C!#3r%:P!#TRE5eO1S6D!#3z'6E!#3z$6FQ4_Q5~!ts&G!zk&6E!zk26F!zk,G!#3z<!s}$!#3z%6E!#3z%HQ6B!{,+6F!{,FQ3>f_!{0K!zI,IQ1tQ!we&I!$_\%!s1$3JO2S6J!#@'U!sz%!{E/i!#3l-KO2S6LO3S6M!{B'S6N!{E1KfjO2S6O!{EEO!{EMP!#?v4^!$;=$6!#3-8!v;'f0Q!v#%Q6F!zP1!sy33K!so@Q1@f_!#z8$0!svH!u^%6:O2S6R!trC3K!szH6<!so=f0!sgA!~u1=!sQ3!~u15aQ6=!t%$=!#K|+6=Q5r!#G32!$Ar1!$Al-|!#@J56S!#LT+6S!|@&T!#3T;H!}_&!#NH06?!#LT16=Q6H!#3R/<1S6VQ5`Q5rQ6Tg03=R!#3R,V!#3R%?3!#VvB!#3J-W!#3J%X!ti$F!ti&Y!#3J&W!#3J2X!#3J+Y!#3J=W!#3J,W!v0&ZQ6U!#3J+X!#3JHQ3>f`!#3MR!~N3j!~N/[O2S6\O3S6]!#M&+6]Q3N!xu2!xE$O3O2S6^!#3}R!t&%!#3R$_!#3R0[fkO2S6!w-$aO3S6b!#3X@`!#3XLc!~]3!#3N9]!#LF'!uP%Q6X!zJ1c!~V81zQ3P!#It3!s/%C!{x1dO1S6e!#L`;!tP$!~;%!tH=!~;1N!sQ3!~;16@Q6N!t%$N!#=|$>ZS6f!xI$N!#=|+NQ1J!}N<Z!{c&g!#3u1!#=|$?o!}P,NQ6Z!}P0@TS6h!#=|%1Jg03B5!}P-h!}P&CV!$%~ImO1S6iO1S6j!vq,k!}`&l!t{$X!t{&m!}`'k!}`3l!}`,m!}`>k!}`-k!}`&nQ6g!}`,l!}`LQ3>fa!}cck!}c/oO2S6pO!#I|'S6qQ1tQ!xH&q!#>_+qQ2:O2S6r!}`P!st%!}R,oflO2S6sO2S6tO3S6u!}R'S6v!}U9s!}UMw!#;@2\!|'9!uY&f0Q!uE%Q6l!zQ1w!#>x4`!uv&x!sy@Q6p!#>$&!sy;S6y!~S/!#4[$zQ!s<+6a!t0=!~0%!t{=!~01b!sQ3!#=E1sQ6b!t%$bQ5r!#7N&bQ5`!#=E5WO1S6{!#<u,{!{1&|!~M<n!|P&}!#4/1!#<u2bQ6n!~K0E7S6~Q5rQ5`Q6|g03FX!~K-~!~K&H9!#<uC!~;,70!~;%7!ti%l!ti%72!~;&70!~;271!~;+72!~;=!s}$!~;&70!v0%73Q6}!~;+71!~;OQ3>fb!~>cl!~>-74O2S75O!#U<874fmO2S76O2S77O3S78Q3N!xx&78Q3J!#=H2{!#=H&79!~fM!s|%!~C$7:!~C'S7;!~F07!#VFL7<!#<u2!#@z8!uD'f0Q!t}%Q7!$2X0!so4!v8+3W!{H$!#<L97!#Um'!sw>!}B1v!sQ3!}B1!#b-/`!#b-,`!yk&=!#Sr$7>Q6vQ3!s+$7=!}j'v!}j85xO1S7?!}j,7?!ss&@!}j;73!|#&!$%a06w!}j3vQ73!}j0IZS7BQ7=Q5`Q7@g03K;!}j,7!$%a%3L\!#T5E6iO1S7!#wa+7!$%a%7E!tq$!#V&%7!$%a&7!$%a27!$%a+7!$%a=7!$%a,7!$%a%7GQ7!$%a+7E!}rRQ3>fc!}ucm!}u/HO2S7I!}u;HfnO2S7JO2S7!sx'!|t$LQ3a!}}'L!}}5!y'$!}}%M!}}J!sy%!}o%N!}o1!%Cf$O2S7OO3S7P!}uDQ!}uJ!u<&f0Q!tu%Q7!$$W0!so4!}u/7?!}u=LQ3a!}u%!sw=!}u07;!sQ3!}u16@Q7;!t%$;Q4>!w@';!#G>$!#RX>2Q!#l$+!{S%R!}f-R!zT&S!}f<!$&A%7T!#451!}f27;Q7!$&A/3N=S7U!#Gw%7Sg03O^!}f-U!}f&Q?!#<RB!}^/V!}^&W!ti$!$&A%7X!}^'V!}^3W!}^,X!}^>V!}^-V!v0&YQ7T!}^,W!}^UQ3>fd!}acn!}a/ZO2S7[!}a;ZfoO2S7\O2S7]O!#]z3S7^Q1t!yO'!#]<$!}i1R!}i+_!}iG!sv%!}[,!$&W&S7`O3S7a!}['S7b!}^<!#Q[27!#^'8!u1'f0Q!tj%Q7W!zM1!so4O!so=!}N%!sg=!}N1P!sQ3!#<E=i!#<E,i!y^&d!$4K$7P!tN$PQ7!$Uc%!s2$=!}s6!$fc%!$&P%!$\b&!sr$e!}\<Y!{q&f!#3t1!}\3PQ7Y!}\0R`S7gQ7dQ7=Q7eg03TA!}\-g!}\&Ub!#<DC!%v1+7h!}\&i!ti$!$+@%7j!}\'h!}\3i!}\,j!}\>h!}\-h!v0&kQ7f!}\,i!}\XQ3>fe!}_co!}_/lO2S7m!}_;lfpO2S7nO2S7oO!#h[@7!$%S&S7pO3S7qQ3j!yV'qQ3a!yV<!~#%!#SQD!sx%!}^%s!}^<t!#<>2d!|m9!tm&f0Q!tI%Q7!%3w0!so4!#<>+c!{R,!#<C:qQ3j!}s%!s|=!}s1b!sQ3!}s17>Q7b!t%$b!#Fj+!s2$!vv61Q1V!{F%u!#</,u!zG&v!}Q<k!{f&w!#3w1!}Q3bQ7k!}Q0WCS7x!}N$=Q7vg03Xd!}Q-x!}Q&ZE!}Q2p!tD$i!tD&y!}+&1o!}+21p!}+,y!}+=1o!}+,1o!uc$Q7w!}%+1p!}%[Q3>ff!}+cp!}+/z!#O@$!}%7zfqO2S7!$^]%!|~?{!#P23S7|!#Fj,|!}'5!x~$!|~%}!|~A!sp%!|p8~!|pJ|!#F0+!t;$!$Z'2!so4!|p/7u!|k=|!#F0&!sw<g01bY!zi$tO2Q4_Q3d!sx$g01iQS80!t0+6!vH$s!vH$g01eIS81feQ2sg01gOQ16Q15O1S82Q1<O2S83g01goS84Q!s9$!w?&4S85Q2sQ83Q!s@+1tQ7pO4!s=3!x8%4S86!s@4!xZ$4S87!sq7o!sq6!yU$4S88!sW7m!sW6!zX$!sn8K!s=6!{>$!s=5C!s=8!{|%!s=5!sT']Q83O1O3S89O3S8:O3S8;O3S8<O3O3S8=O3!s$/!vF%Q4DQ2nQ4<g01hoS8>!tO$dO2O2S8?O6O6Q7yf0!$w]%<O7!xY&!#7E'Q!xY%!#7U+!x^%a!|$%81fd!vY7`!u>,!wl+!w[8]!sO,!wJ8[O4Q!uP1!uN,!u6'j!u637!%vk$g026[S8@Q7JQ21Q1]!#5t&v!s5%!~X$!$wd$Q7N!#GJ$81fc!u0IK!u0BI!u02!s[%!wV+Q!wQ%7K!tT$!u>$X!wN4XQ7?!wI&!#Q8%!t{%:!#T2$81fb!tr@7!trB5!tr0!{u%!tp33X!yC%A!ts%F!ts66{!ts+6{!ts'6u!ts+a!tJ66t!tjA6p!tj-!th,!tU'2!tU06fQ6\Q6z!xb$2F!#wZ%O6Q6xfT!t]&_Q2:O2g01lDS8Bf`!tK@\!tK+S8CQ2:Q4=!y@'6_!y@+`Q8C!sU%!vS36\!xE+6m!vP4QQ20Q6dO1S8DO2Q8@Q3PQ8DQ6e!z`,!s5$!z`/6M!#{8$81f_!u%7L!u%&!#4R$!x44Q!t_,Y!vZ1AQ6RQ3K!v:$coQ!$8R%O6Q6QfF!tJ&9!x:+^Q8!$8a$!{143!{1,!sY%!vE%B!sY%1t!vb'6G!tN13!s5,Q60!vK4!&6\$Q80!$G{'6Q5pg01jlS8Ef[O1!t?%5!$^9$Q8Bf[Q8<Q4v!t?'5i!s{7TO2S8Fg03[fQ3?O1S8GO6Q5^Q8EfZ!s{+I!s{+ZQ8;!s{/V!s{08FQ!sf%OQ8EfY!sf+:!sf+YQ8:!sf/F!sf84wQ8EfX!sf'4y!sf+XQ89!sf/7!sf81@fW!sY&EfW!sm$4s!sP/O7O6Q3o!%FE3;O2S8H!#?#$fbO2S8IO3S8J!sO33CO2S8KQ3?O3S8L!sE4GO2S8M!sE&N!t54?O2S8O!sE&P!sE4!t'$Q!sE&R!sE4:O2S8SQ3=O3S8T!tJ4JO2S8U!u:%g03]>S8VO2S8WO3S8X!sU4NO2S8Y!#Aj+8V!#kk%S8ZO3S8[!sX4jO2S8\!sX01BQ1X!#L6$S8]O3S8^!sZ1aO2S8_!sZ42!s%:M!#`M-!s$&!t&$`O3S8!ss$!wd$cO2S8dO2S8eO2S8fO2S8gO2S8hO2S8iO2Q4!xV$8JQ8i!#ym+V!xX&j!s6$?Q1<f0!xc&cO2!#D'&S8k!sY&8IQ8kQ2n!s2%O2Q8jfBO6Q8HQ8BfV!#472!#Fo$!#8#'!#CY63g!#>ZI3[!#8p@3U!#>Z3!#7W$lQ2;!|5'3oQ8LQ8h!#H7&?!un/3!$EG'S8!$&v$<Q3!z`$nQ8KQ81fVQ8l!#C6$!#5D3?!w]%oO6!t5&NQ8g!t5,8mQ8nQ8M!sl,G!sl&!sY-PQ8f!sY4O!sY+2?!sY5RQ8e!sY4Q!sY,C!sY5TQ8d!xp0!|U$p!v$/8I!v$,!$X#'=Q8q!v4'=O2Q8pfJO6Q8S!xi%8l!#;_,3oQ8XQ8c!#kI0!t+'W!#Km'!y`&WO2Q8U!v:,!#=u13oQ8[Q8b!st'^!st0Z!st3ZO2Q8Y!st,NQ3^!wv4^!#:<'3oQ8^Q8a!t+'k!t+0]!t+3]O2Q8\!t+,jQ3k!t+4k!t++!s{&m!s{0`!s{3`O2Q8_!s{,aQ3m!s{4m!s{'O4!s$3Q3oQ3xQ45!t>'g!t>/3;!#O,+3^[Q1!sv$1>!~H&0O2i2A1z!sI$AQ3fQ3wg03_8!sg$>!s7%O3!s4,!%Z++g03_cS8rQ1TQ3sO2S8!s'$tO2S8uO3g03`@Q!%D|%?!%B,$1>f0!t8$;!s9-Q1>g03`eQ4KO!%>O$:!sJ&3fQ3f!#A>%3fO2Q3wQ8ug03aCS8v!t&'!s%/v!t10!s19!s_'!s~$g03aiS8w!tV+bLS8xQ1v!%RW$O4O2i2B1m!sc$B!s+$@fafa!sd%faO2Q3vQ8tQ!t^9w!t^Fw!t^/Q!tY'Q8xQ1w!tT,!tO/Q1]!#L1,]O2Q3uQ8sg03c0S8yg03cUS8z!tV-x!s%$!tN88z!so'xf0O1!t8&;Q3tQ8sQ8y!tZ$!sr+y!sl0x!sC$r!%oQ%!s<%g03d4Q3sQ3!%=6&3sO2O<O<OBOBO<g03da!yJ'g03eCS8!%_Z$U!s<'!z+&8sQ3s!%}m'SQ3sQ1T!sD/1T!&&B%!zC&:O2!x3%e]!%Jk%Q4W!%HS&]O!%L;$TQ5K!%Kk1-!s%&!vO-!%S#'tQ2w!%S,,wg03fN!t4%g7!s9$0!%Zn'!%S1&4QO1O2S8|O!%S1&O2!sv;Q8|!sJ-!%SW&!%SY+Q!%ST/!%L\$f2!%S^%4O2!%ST$!s4$3O2O!%SVBg03gX!%RNe6!%RNB!%TC%!&p3%2S8}Q4Ng03h<S8~!sG$4Q4OO3S90O!%Rf+!%N|U90Q32Q2i!sl&!u#;7O6!%Sq0!%Unq!%PpE!v1&L!wm%!tz>8O6!tx-!t$@!vj$g03h_S91!vu$8!v{&2kO3!tA'!&ou%2S92O3!s@%4NQ!sW%92Q!%{G'8}O3!%{I,!%VCD!s+$=i2C4__x!s:%Ci2D4__x4!s4$D!s+$7i2E4__p!#3%$Ei2F4__p!sV%F!}59!~r$f4!~K%f2Q1zf0!#\i+S93!~w-93!~w$f5!|S$4U!%W:+5O2f8!#39'1zQ1vQ1wf!%@2$f4!#gi%Q1vf4!#:s$!sj%O3!%WkEC!s+$D!%Ww$!s+$E!s+$Ff0Q1UfdQ1Y!tH'f2Q1TO!&+?'zQ5!&UH-2fdf2feQ5Kf3f^f_O:!w%$4i2G7__sat18!s7$Gi2H3z17!s3$Hi2I3H!s3&I!#BW$r!#?''1tQ3g!#?'3g!#A--3{Q44!#D:-1}O2S94!#>{/!$9''S9!#?E'zQ95!#D:&zO2Q94f:O6Q3y!#D:'1}!#D:,3~Q43!#EJ/2O2S96!t60=!t6,7!t6'}Q97!t6'}O2Q96fFO6Q3|!#EJ+2!t6-41Q42!t604O2S98!t6/1H!t6,!#jF'HQ9!#Bj&1HO2Q98fNO6Q40!t6,4!t6&g02<LS9:!%r6%!#C3&!s7+h!#DA%!s7+e!wP&!s7+_!#c:%!s7+\!#Ez%!s7+Y!#L_$!s7,V!#G:%!s7+R!#La$!s7,L!#[/%!s7+H!#Z5%!s7+D!#K:%!s7+A!#L9%!s7+!&%3%!s7'!&%Y$3?f1g02?MS9;Q2CQ27Q2qO3O7Q9;Q2?!s613!sF23G!s62J!s6'S9<!s9&N!s9,=!s9%1t!s9,>O7Q!sQ%!s0$!sH&3a!sH,?!sC+;Q3j!t>/?O7!#GI,47eO4O4i2J3Hq!#4v$Ji2K2K!#EG$Ki2L3S15!s3$L!#BS$n21!#wz$1012!#x'%!sF$<i2M3S1!#5R$M!sS'01!sS;N3S1!z4%N!t$+!sS<O2S!t#%O!sREP3S1!#6d$P!tTEQ3S1!#6}$Q!sSER3S1!v8%R!sSES3S1!s3%S!sSET2M!t#%T!w+EU2r!sR%U!s~712;000i2V1e!x>$Vi2W2H!%wL$Wi2X2H!%b1$Xi2Y3R!vG&Yi2Z3R!v#&Zi2[3R!u_&[i2\3R!u?&\!s+$@i2]1a!s1$]i2^1c!s1$^i2_4regs!s4$_o").
Qed.

  Lemma blks_run1 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c -> 0 <= n < two64 -> n / 20 = 1 ->
    exists r, msteps RSEGS (mkst regs (0x1cfb4 : word) m rom) (mkst r (0x1d1e0 : word) m rom)
      /\ (getr r 14 = Z_to_bv 64 c /\ getr r 5 = Z_to_bv 64 0 /\ getr r 17 = Z_to_bv 64 0
          /\ getr r 16 = Z_to_bv 64 0 /\ getr r 15 = Z_to_bv 64 0)
      /\ getr r 11 = Z_to_bv 64 a
      /\ getr r 13 = Z_to_bv 64 (n / 20 * -20) /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R12 R14 Hn Hb.
    destruct (blks_calc regs c a n R10 R11 R12 R14 Hn) as (r1 & M1 & S10 & S11 & S12 & S14 & S6 & S13 & S16 & S15 & K1).
    eexists. split.
    - eapply msteps_trans; [exact M1|]. rewrite Hb in S6.
      stepb_tk F_1cbf0 D_1cbf0 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_eq; lia).
      stepz F_1cde8 D_1cde8. stepz F_1cdec D_1cdec. stepz F_1cdf0 D_1cdf0. stepz F_1cdf4 D_1cdf4.
      apply mst_refl.
    - post.
  Qed.
End CRCD.
End GFX.
