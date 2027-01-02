(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/punycode/proofs/lib/A/RT_malsec_rev.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 13 of its 386 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import MState Mem Frame Cells ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs R_sizeclass R_cache_defs R_prim_defs R_thread R_tlsgetaddr R_glue_defs R_sec_defs R_fs_defs RT_state RT_rep
  RT_trans RT_facts0 RT_sep RT_freelift RT_geo0 RT_fkit RT_sys_stmt RT_vis RT_malsec_state.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_malsec_rev () := KReplay.lz_vm "##dpI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic2eq00!s@29Datatypes4bool00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2AS8AsanAcct=page_allowedbK!tD<list02!td=prod!u+/!vV4Z!u&a1A?RT_malsec_state3shw!t~B1C4ELinuxProcessSemantics?!s<25State9!v&$baseK!wDA1!u@a8RT!u9%9rtA!wB%!t?B2C:!t?_=!vY,rev3Rev8rv_pages!z@83and00C56Stdlib6ZArith6BinInt1Z2le!uwa!t^17p_first!sza6Shadow4shad!u0>t!sB<3add!~V>Z02!sa<6modulo!sd@1!vQo6p_la!vPc!zE+4smsz!#498or!}mc6Layout?K_LOW_SHADOW_lo!s{vhi!s{h@K_HIGH!tyr!s|2hiC!}/8no!xC`3Lib5Frame7outsid!}_p5W_revC!#<,?;bv_unsigned!#4cr7rv_!~=@3div!#<fF1!#3qg3SHB!x486eq_indC!#7z:3orb!sC<4andb!uX=le!sa=3fst!#;8Vsize!s{=sndC4!t]&4Bool!s'$;orb_false_r!sb<9andb_prop!#4Xi5pg_dn!ssnup!#7{<leb_!#;0p;!#?G'_Z!|UAD!|U-_in_range!sYA:bv_modulus!u&qg_dn_facts!xv+9micromega9SatDivModCZ_mod_nonneg!s,&!v{<>pow_pos!sNC3pow!#:874True!#@2=:pow!t''!u+Bdiv!u+1I!sW5:ZM!s1';!t8%!vu$!#Hv>list00K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6option02!wk<8B!sl&C!z\@CZ!sT$Checker_soundK!#Ca7eq01!srA=!sr0C!zj<4find!#3zrup!#3z$K!tq@!}C02!x[D5Psatz06!sOK!xc=3nat!sEC1!t5K4!z=>3Pol01!#Jy?3!vBN1!#4??3!sD@!|[J!}MF3!#?U<app!|x=prod01!#;N@7Z_to_bv!#CjaRT_sep?!#Gm%_app_inv!#:&75Fals!#:'>7div_mo!#F7=mul!sC<=mod_pos_bou!#7M=:comparison!#]W-!sL>2K!#<H<1!#KMb9LiaTuning9zify_done!#5yE7!yzI!#9@F6!#Ca<divide!#>{<mod_!sJ%!#`09x!#;V7!}';3!~gK5!sOK7!|rE5!#78n<!#F8+eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Lemma allowed_of_window : forall A lo hi p, In (lo, hi) A -> lo <= p -> p + 4096 <= hi -> 0 <= p < 2 ^ 64 ->
  page_allowedb A (Z_to_bv 64 p) = true.
Proof.
  intros A lo hi p Hin H1 H2 H3. unfold page_allowedb. apply existsb_exists. exists (lo, hi). split; [exact Hin|].
  cbn [fst snd]. rewrite unsigned_lit by exact H3. unfold page_size. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma page_meet : forall p s e lo hi, p mod 4096 = 0 -> lo <= s -> e <= hi -> p < e -> s < p + 4096 ->
  pg_dn lo <= p /\ p + 4096 <= pg_up hi.
Proof.
  intros p s e lo hi Hp H1 H2 H3 H4. unfold pg_dn, pg_up. apply Z.mod_divide in Hp; [|lia]. destruct Hp as [q ->].
  pose proof (Z.div_mod lo 4096 ltac:(lia)). pose proof (Z.mod_pos_bound lo 4096 ltac:(lia)).
  pose proof (Z.div_mod (hi + 4095) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (hi + 4095) 4096 ltac:(lia)). lia.
Qed.

Lemma pg_dn_facts : forall x, 0 <= x -> pg_dn x <= x < pg_dn x + 4096 /\ pg_dn x mod 4096 = 0 /\ 0 <= pg_dn x.
Proof.
  intros x Hx. unfold pg_dn. pose proof (Z.div_mod x 4096 ltac:(lia)). pose proof (Z.mod_pos_bound x 4096 ltac:(lia)).
  split; [lia|]. split; [apply Z.mod_mul; lia|]. apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia.
Qed.

Lemma pg_up_facts : forall x, 0 <= x -> x <= pg_up x < x + 4096 /\ pg_up x mod 4096 = 0.
Proof.
  intros x Hx. unfold pg_up. pose proof (Z.div_mod (x + 4095) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (x + 4095) 4096 ltac:(lia)).
  split; [lia|]. apply Z.mod_mul. lia.
Qed.

Lemma page_base_Z : forall a : word, bv_unsigned (page_base a) = pg_dn (bv_unsigned a).
Proof.
  intros a. unfold page_base, page_base_of, page_size, pg_dn. pose proof (bv_unsigned_in_range 64 a) as R. unfold bv_modulus in R.
  pose proof (Z.div_mod (bv_unsigned a) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (bv_unsigned a) 4096 ltac:(lia)).
  rewrite unsigned_lit by (split; [apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia | lia]). reflexivity.
Qed.

Lemma page_base_eq : forall a : word, page_base a = Z_to_bv 64 (pg_dn (bv_unsigned a)).
Proof. intros a. reflexivity. Qed.

Definition p_first (P : Z) : Z := pg_dn (shad P).
Definition p_last (P n : Z) : Z := pg_dn (shad (P + smsz n) - 1).

Definition W_rev (Σ : rtsA) (P n : Z) : list ivl :=
  [(shad P, shad (P + smsz n))]
  ++ (if page_allowedb (rtA_allow Σ) (Z_to_bv 64 (p_first P)) then [] else [(p_first P, p_first P + 4096)])
  ++ (if page_allowedb (rtA_allow Σ) (Z_to_bv 64 (p_last P n)) then [] else [(p_last P n, p_last P n + 4096)]).

Section Rev.
Variables (Σ : rtsA) (m : mem) (P n : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis HG : sgrant_ok Σ P (smsz n).
Hypothesis Hn : 64512 < n <= 0x8000000.
#[local] Notation L := (lay Σ).
#[local] Notation A := (rtA_allow Σ).
#[local] Notation msz := (smsz n).

Lemma rv_map : 0 < P /\ P mod 4096 = 0 /\ P + msz <= l_ACEIL L /\ (P + msz <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= P)
  /\ SEGTOP_A <= P /\ 72704 <= msz /\ msz mod 4096 = 0 /\ msz <= 0x8004000 /\ l_ACEIL L <= 2 ^ 47 - 0x800000.
Proof using HA HG Hn.
  pose proof (rta_sp0 Σ m HA) as ((W1 & W2) & _). unfold rtA_sp0, sp_window_hi in W2. clear HA.
  assert (AC : l_ACEIL L <= 2 ^ 47 - 0x800000) by (unfold l_ACEIL, STACK_WIN; lia).
  destruct HG as ((G1 & G2 & G3 & G4 & G5) & _).
  assert (RZ : rz_size n = 2048) by (apply rz_size_big; lia).
  assert (ND : needed n = 8 * ((n + 7) / 8) + 2048) by (unfold needed, rounded; rewrite RZ, !Z.max_l by lia; reflexivity).
  assert (E : msz = pg_up (needed n + 2048) + 4096) by (unfold smsz; rewrite RZ; reflexivity).
  pose proof (Z.div_mod (n + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)).
  pose proof (pg_up_facts (needed n + 2048) ltac:(lia)) as (U1 & U2).
  split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|].
  split; [destruct G5 as [G5|G5]; [rewrite E in G5; lia | exact G5]|].
  split; [lia|]. split; [rewrite E, Z.add_mod, U2 by lia; reflexivity|]. split; [lia | exact AC].
Qed.

Lemma rv_shad : shad P mod 512 = 0 /\ shad (P + msz) = shad P + msz / 8 /\ msz / 8 mod 512 = 0 /\ 9088 <= msz / 8
  /\ SHB <= shad P /\ shad (P + msz) <= K_HIGH_SHADOW_hi
  /\ (shad (P + msz) <= 0x8fff6e00 \/ K_HIGH_SHADOW_lo <= shad P).
Proof using HA HG Hn.
  pose proof rv_map as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9). clear HA HG.
  unfold shad, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *.
  apply Z.mod_divide in M2; [|lia]. apply Z.mod_divide in M7; [|lia]. destruct M2 as [q1 E1]. destruct M7 as [q2 E2].
  rewrite E1, E2 in *.
  assert (D12 : (q1 * 4096 + q2 * 4096) / 8 = (q1 + q2) * 512) by (replace (q1 * 4096 + q2 * 4096) with ((q1 + q2) * 512 * 8) by ring; apply Z.div_mul; lia).
  assert (D1 : q1 * 4096 / 8 = q1 * 512) by (replace (q1 * 4096) with (q1 * 512 * 8) by ring; apply Z.div_mul; lia).
  assert (D2 : q2 * 4096 / 8 = q2 * 512) by (replace (q2 * 4096) with (q2 * 512 * 8) by ring; apply Z.div_mul; lia).
  rewrite D12, D1, D2.
  split; [rewrite Z.add_mod, Z.mod_mul by lia; reflexivity|]. split; [ring|].
  split; [apply Z.mod_mul; lia|]. lia.
Qed.

Lemma rv_pages : p_first P <= shad P < p_first P + 4096 /\ p_first P mod 4096 = 0
  /\ p_last P n < shad (P + msz) <= p_last P n + 4096 /\ p_last P n mod 4096 = 0
  /\ shad P + 4096 <= p_last P n
  /\ ((K_LOW_SHADOW_lo <= p_first P /\ p_last P n + 4096 <= K_LOW_SHADOW_hi)
      \/ (K_HIGH_SHADOW_lo <= p_first P /\ p_last P n + 4096 <= K_HIGH_SHADOW_hi)).
Proof using HA HG Hn.
  pose proof rv_shad as (S1 & S2 & S3 & S4 & S5 & S6 & S7). clear HA HG.
  unfold p_first, p_last. rewrite S2 in *.
  pose proof (pg_dn_facts (shad P) ltac:(unfold SHB in *; lia)) as (D1 & D2 & D3).
  pose proof (pg_dn_facts (shad P + msz / 8 - 1) ltac:(unfold SHB in *; lia)) as (E1 & E2 & E3).
  set (x := pg_dn (shad P)) in *. set (y := pg_dn (shad P + msz / 8 - 1)) in *.
  split; [lia|]. split; [exact D2|]. split; [lia|]. split; [exact E2|].
  unfold SHB, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *.
  apply Z.mod_divide in D2, E2; try lia; destruct D2 as [qx Ex]; destruct E2 as [qy Ey]; rewrite Ex, Ey in *; lia.
Qed.

Lemma rev_munch_hyp : forall a : word, page_allowedb [shw P n] (page_base a) = true -> page_allowedb A (page_base a) = false ->
  ~ outside (W_rev Σ P n) (bv_unsigned a).
Proof using HA HG Hn.
  ltac2:(KReplay.run1z (kr_t_RT_malsec_rev ()) [] "#%Dnp%1p%2p%3p%4p%5p'2p'3g0000g000Sg0011S10Q!s%1g001VS11O1O1S12O1S13O!s4&4O1S15O1S16g002;S17g002US18g0035S19g004KS1:g004kg005KS1;Q1;O2S1<g005ip,1Pp,1nO2S1=g007;S1>Q1<O1S1?O3g007[S1@f0O1O2g008SS1AO3Q17Q18Q!t0$93S1Bp,2ΣO1Q1@f1!sQ&:DS1C!si$:dg00<=S1DQ1Dg00<XS1Eg00=4S1Fp,1PO1g00>HS1G!s4%O2S1Hg00?RS1IQ!s<'g00?nS1JQ!s[-@KS1KQ!vV4Q14!vE'L!s/%O1S1MO2S1NO2S1OO2S1PQ1D!u?$;g00@iS1Q!t$+Q!sR%Rg00AIS1SO3S1T!sU$DQ1Ig00Ag!vX/UQ1GQ1Jp,1Pg00C:S1V!sA$1O!wy$WO2S1XQ1EQ1WQ1JQ1U!t-&YO2S1ZO2S1[!tZ+Q1Q!sG,\Q!tJ%]!sE$E!sc$G!tq-Q1UO2S1^g00DFS1_!sM%g00D`!uB+O2!s`$Yg00F5O2O2!sK+GJS1!sN8H`S1aO2O2O2S1bO2S1cO2S1dO2S1eO2S1f!sl&PQ1fg00J6S1gg00JOS1hg00K]!x~$!vA+3S1ig00LoS1jQ15f4!t&$1f0Q!wK&HQ1OQ1fQ1gQ1hQ1iQ!sN%8!sN%pB1000f0!sN-DQ1TQ1e!sW3<!t#,!sE%DQ1[Q1d!sN3@!sN,!w@%XQ1Z!sN6D!tO3!sN+DQ1]Q1c!sW3H!t#,!sE%DQ1^Q1b!sN3L!sN,^Q1bg00MY!xq1!xU+KQ1LO1S1kO2!x|&l!sP-W!y&/g00O1S1mQ!z>'!sd$3O1S!zf%oO2O3S1p!t81oQ!t&-q!z$'!|d80g00ONS1rQ!s%&!t&$s!|m%t!|x'!}$,uQ1oO2S1v!z2+P3Q!~D/w!t='WQ1aO2Q1_!s4'!tN9!s%'!tO+0!s/4!s%8!tj4!s$H!{x%`!u$-!{y%xO2S1yO2S1zO2S1{O2S1|!{y&lQ1|!x\3Q!x\,!sE%DQ1pQ1{!sN3U!sN,!sE%DQ1qQ1z!sN3Y!sN,!sE%DQ1vQ1y!sN3]!sN,!sE%DQ1wQ1x!sN3a!sN,wQ1xg00Q<S1}Q18g00QXg00R5g00RSS1~g00S0!yQ$;Q1=O3!si%Q1@fd!xA$20O2Q1~Q1JQ20g00SMS2!#8_$TE!s]-!vg$22Q1CO2Q18!#9G$f0Q1AO3i201bpB0120fcQ2!sb$bQ22O1O6!#9p%22!sP$g00UAQ!tc$UdS2!yr-1S24!ti,e!ti%5O2S26!tl'5Q!tg&W1Q1WO1S27O2S28f0O3!|0'8Q26Q!#;8,28!s4$!xZ&!#;K$~Q!t9/f!t9%9O2!s^/!tA&9!tA$Q27!sD+!wO1g!wO,!t&7h!zA%!t#5!sH+i!zt$!t33!w<%!u#,f1f0!sC+Ef2f1O2!#5:$S2:Q1E!sF%S2;!sX,!sJ$!sX$S2<!sR%Q2<Q1Ef3f2!sd'g00X>!sc%f1n20010!s#$12!s-%0i211m!xH$1i221n!s1$2S2=!tr&2:pB1121!s+$2S2>f0!uw0k!v{%?f2!u0$Q24Q2?O2Q2=Q!sR$!v%/m!v%+S2@Q27f3!sZ&@!v9&}!tC$!sU'n!~N%;!s}%f0O2i231z!tp$3f2Q2!{P&fnO2O1S2Ag00X^S2B!s`$6!t\'A!t$5o!t$-1Jf0!#=P$27O2!t'&1!t',o!t'%CQ2B!s^$6!#>4%2C!s\,g00Z6Q15fp!zE&EQ1S!sf&pO2S2DO2Q1IQ2Dg00ZiQ15!yM%g00[R!sN&qO2S2Eg00\jS2F!#?W'2G!st'UO2!s1'!s?$H!s4'\O2S2I!x^%!yJ'Jg00][!#7Z&1!}5%K!s6$4O1S2LO2S2MQ1IQ1SQ2K!t%+2L!tx%1Sg00^CQ2K!s9$S2N!yh'!t0'O!sX'KO2S2Pg00^`S2Qg00_<!s]%f1O3pB!y{%42Ha!vz$4S2RQ2PQ2Q!sf'!t$/!sF$SQ2F!#C~12T!uc'!#AQ+!uw,RO2S2U!tm1Vg00_`!#<e,nO2S2W!sY'!#D<'!s7'n!s1,o!ua3Xp-!#6^$>g00`QS2YO1g00a=S2ZQ!s3']S2[Q1;f!#4o$b;S2\Q1;!sB$bYS2]g00c=S2^!s;'chS2_g00dGS2`Q2`g00dgS2ag00eGS2bQ!sQ&Q2_Q!sG$Q!sB%kS2c!sB:fOS2d!#Gc$g:S2e!u&$SO2S2fg00g]S2gg00hDS2h!sA$!}?$iO4g00hgS2jO7S2kg00iGS2l!t27f3O6O7g00ikS2mQ2`O1Q2kO8g00jM!sW,aO2S2ng00jof0f2g00kaS2oQ18Q1!}D$7!#:f$l;f0f!#6<&dg00lg!u%%f1O3O4S2pi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!z$$8i294__p!s4%9!x2'!}T&!#5h$!xc'!#6m+!zC$8!s+$9f0!{q$!}U$wO2S2q!zl$Q2qf6O3i2:7__arith!tL$:i2;6__sat8!s6$;i2<!s6%9!s6$<i2=7!s6$10!s7$=i2>!s7&1!s7$>i2?!s7&2!s7$?!#3U%!u&$23Q2EO1S2rQ2E!#3V%!#48$r!|3$O!#Jg&!#Du&!s>&Q1S!#6e$1SQ2r!sN-!s|'!uW%rO2S2sO1S2tQ2s!t-&s!t-$t!t-:t!t-5t!sL%!#<20s!#<2+!tB1tO2S2uO1S2vQ2u!tB&u!tB$v!tB1!s[-uO2S2wO1S2xQ2w!s[&w!s[$x!s[&!tu1!s_'v!#7p$y!u+5y!u+12q!#K%0!wB%qO1!s@$!y&,xO2S2z!tH$3Q2z!#4[%!tM;y!tM%{!tM5{!s[=z!s[%|!s[5|!w-5{O!#@:-!so1|O2!#QX'!sl-!sE'}O2O!#4h$mFQ1WQ2F!sB,~!sa&f0O3!#6t,!t',p+01@!t-+!|X'Q2GQ2JQ2MQ2OQ2RQ2SQ2TQ2VQ2WQ2X!tn$!s%+:Q2Yg00n^S2}g00oJS2~Q1;g0103S30!s1&\S31Q!s%'g011;S32O1O1S33O1S34O1S35O2S36Q!sf$Q!sa$Q34O2S37Q!sz'1ZS38!s1%2C!s-&d!#;l$2S39!s\'3O2S3:O3!s6'2O2S3;O3O3O3g013BS3<O2Q1>Q2YO1O3Q!#8\'13nS3=!t$%4LS3>Q1;O1f1Q!s;$!s+&!#8}$!t3$?f4Q!sK&O4f4!sG0!u2$@f2!sG,O4O4Q!#9T%Q2]!#7O6Q!#8r8Q2d!t#$!#8h$!#O6@!#OH=!s%G!#?Y$3A!#O2=!s$BS3BO2Q2gQ!#:L$3AO2S3CO4Q2jO7Q!#9u'!uv]uO2S3D!t0,!u0&!#Af'3E!y#%F!tBhig014jS3Gg015QS3H!uK$CQ3FO3!t/g!sw+!uT&MO2S3IO3S3J!uY12O1S3KO2S3L!tF4kO8!s$%Q2nQ2!#<S$5!#<Y$!#<P$!#<H&@4__x!#GT$@i2A4__x3!s4$Ai2B4__x4!s4$BQ!~E0EQ3B!#<c'uf4O!#>J$;f2Q1Jf3f5O!#Jd%1Jf4!u9&Mf5!sW&Sf4!#Bx0!s+2!#=N&@!s+$A!s+$Bf0Q1oQ1U!#Z],WfRfVf^fgO!#=?$:!#=E$!#=;$!#=0$!#<}$!#<r$i2C!#='%3!s7$C!#5W&WO2eO!#<9,1WQ27O2S3NQ1IQ27Q1JQ1W!#:f'S3O!#7>,7!uU&P!#[+$3Q!sp%3OQ3Q!#7~1p+01A!#8%'!sH&!s?'DO2!yu$3f0O1!t'$hg0164S3RQ1<Q1:Q1<g016QS3S!wM'!v$,O4Q1?O3S3TQ!sV&8Q2Z!#h<$3UQ19Q!#go'g0171S3VQ15!#HT,O2S3WQ1?!t7%Q!t2,!#I5'N!t2+Xn!#Q4&20000S3YQ18Q!t52Q!t0&U!t&%Z!t&7UQ1Y!s|+[!s|3\O3S3]O3f!}s$^g017WS3_Q3TQ3]f2f0O4!ww$hQ3T!#ET$h!s?$!#<s'!s?$3!s?+3O2g018lS3`f0!sD&5!sD+6O2Q3_Q3YQ3\f7!t'/Yf7!sL&\f7!t'/Yf8!s?+8O2Q!s~+Yf:!s?+;!sV&g!ys'!w{&f<O2Q1If<!z>$O2O1Q2QQ3`f6!sR6>!sR%>!sR02o!yG&@!#Ln$!}7$?!s7'3S3aeQ3a!sM&!y~+VO2S3b!sV+AQ3bO3S3ceQ3cQ2F!{7,d!#?A&7!#Nb-3PO2S3e!#Mn/3f!#>a&FfCQ1MfJ!#?F0fD!#?61!#?08g019IS3g!#OR13h!v/$!}#%n!|t&iO1!s9'!sS+Jg019jS3j!sM$oO2Q1Q!sr3kO2O3!u,'lg01:GS3!#fS-nQ2og01:ng01;TO2S3n!#Sc%1nO2eO3S3o!wd'SQ3k!w_$Q3k!t-&pO2S3qg01<:S3rg01<VS3s!tT3teS3uQ3tQ3g!#R~0!u`-M!u`&vO1S3w!s<'!sS+JQ3j!sK$m!sh1O2Q1R!u[,Q3!sF0Q!uD,MO2eS3x!#_v$2U!s=$R!si'3rQ3s!#Ti13yeQ3yQ3gfN!tz%!td'fO!t]/fO!tV+Q!s2&S3z!t`0!s=$Q!tJ'!vh&z!vh&z!tR0fP!sh&{eQ3{!vN$U!tL1!s7$!v+/U!tN+\!u~2U!tE/2I!ui$\!ui2!#ZL%3|eQ3|Q3g!{v'!t>,!#8^$!t>+!sF&O2!|%$!t>/!s@$!t>+3e!uU$P!t>1!||+}eQ3}!#5n&;!#Eb&!#E`&!#Dw/2O2f1Q3?!#DkCg01=jS3~!#?S8b!#A2U!#?b$!#B7%2S40Q2gQ2i!#?e%S41!#ArE>NS42!#@U,!sq&!#Ar&O7O6!#@V&g01?5!#C%VQ42Q40!#AL'!sS?43!u:0O7!#AjB!#Ab$!#AZ$!ww-DQ2;Q1I!#XW$O2Q3`!xx&1_Q1If1!#:@$Ef3f1!#5a+!#@{4f0Q1W!#8G+YfJO4!#@k$!so&X!#pA,!#@;$fXO2O2ei2D3H1!sS%Di2E3H!#@v%Ei2F3H!#W0%Fi2G3H!#WN%Gi2H3H!#Wl%Hi2I2H!#X1$Ii2J2H!#B4$Ji2K2H7!s2$Ki2L2H!v,%Li2M2H!v?%Mi2N2H!tJ%Ni2O2H!tI%Oi2P2H!t;%Pi2Q2H!t:%Qi2R1H!s1$R!s+$!#C;;!s+$Ci2S!#CA%!t2%Si2T5heq_x!s5$Ti2U6heq_pb!s6$U!vJ&@!vJ5@!~y%!wz%!#6k%f0Q1SO3O1S4!#>3$!#Cc%!#k`&SO3g01?YS45f2f3!#l?'46Q45!xH'!sZ'3!s5%SO3S47!xq&47Q45f3!#Fu+g01@9f2f1f0O3!#l>8!#eG$!#qa$i2V1!#eL$VS48!u4&44Q46!y]-!s+%VS49f0!#8B/!#>f'B!#>f,A!s7'3S4:eQ4:!#>f2XO2S4;!sV+CQ4;O3S4<eQ4<Q3dQ!#>3-EQ1MfL!#>31F!#5@%!#>3@!#5@4!#R|$!#51'!#4m:!#MY?IQ3GQ2f!~2'6!~0;Q3v!}_+f!zY%!#Jc%S4=!zQA!zF%!z=%!z3%p+01IO4Q45Q1M!#iW-48Q!w[%U!wU0D!wU-C!s7'3S4>eQ4>!wU3ZO2S4?!sV+EQ4?O3S4@eQ4@!wU3GQ1MfN!wU2H!wU=!ua1S4A!ud:!u^&f~!u[,U!uU,!xt$!uT,F!uT-E!s7'3S4BeQ4B!uT3\O2S4C!sV+GQ4CO3S4DeQ4D!uT'F!u9$fO!uN2I!uN1!u36!u,'M!u,'fE!w[-!#=<$!u,+H!u,-G!s7'3S4EeQ4E!u,3^O2S4F!sV+IQ4FO3S4GeQ4G!u,&!t^0!tX'!y<,!#s{$1@]S4H!#4D&!#Cp03j!#u,%S4IO3S4J!#u0$!#JH%;Q4JQ!sa3UQ!sQ%K!sQ,8!sQ$K!sQ2fQ!sP$!sM,:!sA,S!sA$!t&327!t&&L!s[,<!t&$L!#6r%Y!#6r4Y!#M2$HQ1IfZ!sE/!w<+[!w<-Z!s7'3S4MeS4NQ4M!w?221O2S4O!sY+\Q4OO3S4PeS4QQ4P!#3s0!#c+4!s%%!#c2$1A7S4R!#bE01Q35O1S4SO2S4T!sB'!vb$39Q37O3Q!#av$Q2}!#bk'Ac!s-%BL!t+$MO2!sK$S4U!t'41Q4SO1S4VO1S4WO2S4X!t34!sS$4VO2S4YO3S4Z!sH&!t^,6!tX$!s$'Q3<!#:y$!#cL2!#c2/!s+&!#cN%6!#E$%5O2S4[O4f2Q3@O4!#cf1!sT'3!sT&6O2S4\O4f6!#cQ-!#cO`!#E/'0!#bS,4]!#DI$^Q!#D_'3EO2S4_!#EG'`!#`ZaQ3Gg01C5S4a!tV-rQ!tI%Q3I!#`b'S4b!t:c2gQ4^!#aYf40Q3GQ!u%/4]!t|1!t,a_Q42!#bf%40!s}$S4c!u~+d!t'C41!sH,!wED!#Hv+S4e!#c<&!#c@D!#HT-!#c$$i2W4__x5!s4$Wi2X4__x6!s4$!~]8If4!#C@+f1Q3jf6!#6g%f!$13&6!sF+4Q!s<%If6Q1Jf5!#Ps'Ef6!#\4$!sM$6f7!#Oi&!s+D!#cm7!s+$W!s+$Xf0f=faf!#[N+!#8d'f`f6f<fmfDp+01lfvO!#=S$!#d0:!#9o%!#6`'!#@''3Q1}Q16Q1@!#6U$1!s3$!$J`%!#`[+!$4B$C!#8y%0p+01o!#`o%23Q4O!}^%gg01CX!so&O6S4h!sq6Q4g!sr&S4i!$1F$f\!wW$!sQ5!t0$f0!w/%CO3i2Y2p!$9u$YS4j!#Ff,f!$9v+3W!sR$!t%$!s4%8Q1h!#c$$f0Q1?Q!#cG2f_!$2N%0fSQ1Cf0O6Q1hQ3Xf^O!#`K1!t='_O2Q1If_Q1NO!#`K-0!sR6a!sR%a!sR0!#;A'c!#;A,b!s7'3S4keS4lQ4k!#;A29O2S4m!sY+dQ4mO3S4neS4oQ4n!#;A53hQ3lQ3oQ3qQ3uQ3tp-0!$%{&!#;\8!#:u'Q!#w#+7!#;9%S4pQ!#v,$!sP2!#:X&4TO3S4q!s^-:!#:>'!#:<+!#:>G7Q4[!#:,3!#9{$7O2S4r!#vm/7!#:,-f7!s~64\!sK/f3!s2-2!#:jO!#Y2Vf!#qt,0Q3K!|B%s!#5S'tQ!$0z99O6S4u!#7zE!s=9!#MWV!#t%%nO2S4v!#Mb3!#8&G!u_%sO2Q3G!#9B&a!s+$v!u|-!#w@$4wO3Q4s!#:\'O8S4x!#:a`3!#9Q/!#:PC!#?-C!#_+m!#^t$!#>H,!sS@^Q42Q!#<l'!wG1!v7Y!#?mk!#|b$4w!{%+y!w-D!#>z,!{S9:O6S4z!#>F-!#>JV!#>B$!#>:$i2Z4__x!sR%Z!s+$9i2[4__p!#8D$[!#5f?!$8u&6O2f7O2Q3i!#V0'S4{!#7+%!#g9'nf5O2f8!#g/,!sG%3!$G=$If7!#>k$DQ1Ef4!#sF$If8Q3M!#ak1Ef6f9O2S4|!tN$uf9!sQ%9Q1Jf!#g[%4}O2f@!#?TI!#?`O!s+$Z!s+$9!s+$[f0Q3`Q3pQ3k!#o4'flQ1o!#c2+k!#;9+2f3f@fAf:fxp+01Rp+027O!#Ri$:Q3`e!s0$P!s+$Q!s+$R!#@H@i2\2_H!wu$\i2]3Ho!x&%]!$LA$!#_#/!s/&!s_$]i2^2H!#d%$^!s+%i2_2E!yb%_i2`2Hx!sp$`!#|f$EQ1WfZO2Q!#Q-$!#P]9!#<,A!#P^'!#Nt'36!#P@2Q!#O~8WO1S4~!#R|$!sM%!#P%&4Y!s/'q!#O_8!tI2Y!#Pa36!#Qn4!tT34~!tG+!#=g+XO3!sT'!#Q3-:O3S50!#Q6;!#=x@@f7Q4\!#<g0!#>#14[f3Q4r!#=p2!#Pwf3O2S51!#5`/S52!#5cC!#8;84u!#MeL51!#Me$5!#oU+!#62C!#Q-`!#97$!tL%2i!tL&4!#Q<r3L!#Q4k!w^&c!tqj42Q51!tfh4!tf$_!sr3!#Ql0!#:Lb!#:D-!#3l<E!$5z$Q1Df8Q1If3!#97&!#9d$2Q3jf8!#8s$55!#9o$8Q1Jf3!#Qm'!sN$5Q!sD%E!sD%!#R]%56!#9a$7!#9j$EQ4}!s0%!sZ$8f9!#R@K!#9j[f0Q3Nf=fafA!$6L$Q1Uf`f6fcf<flf@p+01`p+01afuO@!#9M$!#97@!#RY+UO3Q4hQ!#Q3,!#PX$U!#PR-Z!#PR/Z!#PR5[!#PR;R!#PR-[!#PR4U!#PL,Y!#PL;U!#PF,!sL-!#Oz$!#OQQ!y_=!#OW34YQ50!#Nl'!sB2!#bb,4p!#O;S@f2!#8A$8!#O658O2f5!#8Y,8!#O3/8!#O36r!sK/!s20!$%T$O!#O-Z4tQ4z!#7?E!#Kif!$FGK!#:=D!#Kim3C!#KiS3J!#KiN!tb:!#J28;O6!#=lG2O2S57Q42Q!#<MM!#<'K43!#<'%8!wxJ!#L}D!#9f@8Q2gQ57!t<4!vC9<O6!#9~2!#:$fi2a4__x!sR%!$#j$9!s+$[i2b4__p!#aI$b!#3oE!#M`&7!#M8$Q!#MT'8!#MT+6O2f9!#MT32f4!#:E$6!#MH$DQ4|!#L{$56!#MN1Df>!#e{'!#;H&9!#;9$If;!sV$!#Mg%;!s0%59f9O2fC!#:qU!#:wTa!#:}$!s+$[!s+$b!#Mo%N!#Mr8WQ1UQ27fk!#Mi,nfw!#Mk&1AOD!#;D$!#MkV!x$$\i2c3Ho!x5%c!#MeAc!s+$^!s+-_!s^$`f0O!$-D-211000!s'$i2d2E!$Ok$di2e2q!s2%e!t8%i2f1x!t=112f!s]$g2E!tc%gi2h2q!s2%h!to7!sX'i2E!#<r$ii2j2q!s2%j!sX?k2E!$g<$ki2l2q!s2%l!sX?m2U!#P\$m!w$%i2n2Q!s8%n!s8'o2R!|v%o!s8'p2R!$5#$!}B%!w^%`!wF'q3Ho!tI%q!wF?0!wF$!#RS-11!wl8]!sL%!sx2!sR4i2r2H!tq%r!sR$rQ1gQ3^O!%13,f1O2O1!yp%Y!s+$f!sQ$mi2s2U!u'%s!t]+!yK9Ri2t2Q!x-%t!s+$n!u]BRi2u3Q1'!s3$ui2v2Q!t9%v!uD21!s_3!v8BRi2w2R!#W-$wi2x2X!x%%xi2y2X!$9^$y!s8%!wo-y!s2'0!s>$012y!|6B!};%Pi2z3_H!u1%zi2{2S!#tL${!w[=!uv'|2S!|7%|!sRE}3_H!s3%}!sSE~2S!|#%~!sRC!s+$\!sL?!v4+\i302R7pB0130!s~Ho!txD312R!vM$31i322R!v,$32!w@2!xp<!tL@p!tLE32R!vF$33i342R!x3$34!tL_!vL+^!s+$P!s+$Vo").
Qed.

Lemma dsj_within : forall (W : list ivl) lo hi a k, Forall (fun p => lo <= fst p /\ snd p <= hi) W -> (a + k <= lo \/ hi <= a) ->
  disjoint_from W a k.
Proof.
  induction W as [|[x y] W IH]; intros lo hi a k HF H; [exact I|]. apply Forall_cons_iff in HF as [[H1 H2] HF]. cbn [fst snd] in H1, H2.
  cbn [disjoint_from]. split; [lia | exact (IH lo hi a k HF H)].
Qed.

Lemma rv_within : Forall (fun p => p_first P <= fst p /\ snd p <= p_last P n + 4096) (W_rev Σ P n).
Proof using HA HG Hn.
  pose proof rv_pages as ((R1 & R2) & R3 & (R4 & R5) & R6 & R7 & _). unfold W_rev.
  apply Forall_app. split; [apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]|].
  apply Forall_app. split; [destruct (page_allowedb _ _); [apply Forall_nil | apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]]|].
  destruct (page_allowedb _ _); [apply Forall_nil | apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]].
Qed.

Lemma rv_app : forall a k, (a + k <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= a) -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros a k H. pose proof rv_pages as (_ & _ & _ & _ & _ & X). apply (dsj_within _ _ _ a k rv_within).
  unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
Qed.

Lemma rv_grant_apart : forall b gn, In (b, gn) (startup_grants L) -> apart P msz b gn.
Proof using HA HG.
  intros b gn Hin. destruct HG as (_ & Hap). pose proof (ART_wf Σ m HA) as (HL & _).
  assert (HM : maps0_ok L).
  { unfold layout_ok in HL. destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
      & _ & _ & _ & _ & _ & _ & _ & _ & HM & _). exact HM. }
  destruct HM as (HM & _). pose proof (proj1 (Forall_forall _ _) HM (b, gn) ltac:(apply in_or_app; left; exact Hin)) as Hin'.
  cbn [fst snd] in Hin'. pose proof (proj1 (Forall_forall _ _) Hap _ ltac:(unfold rt_maps; apply in_or_app; right; exact Hin')) as X.
  cbn [fst snd] in X. pose proof (g_grant Σ (geo_of_ART Σ m HA) b gn Hin) as (G1 & _ & G3 & _).
  pose proof (rta_sp0 Σ m HA) as ((W1 & W2) & _). unfold rtA_sp0, sp_window_hi, l_ACEIL, STACK_WIN in *.
  assert (Hgn : 0 < gn) by (unfold startup_grants in Hin; destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; injection E as _ <-; lia).
  rewrite !unsigned_lit in X by lia. exact X.
Qed.

Lemma dsj_pad : forall p a k slo shi, In (pg_dn slo, pg_up shi) A -> slo <= a -> a + k <= shi -> p mod 4096 = 0 -> 0 <= p ->
  p + 4096 < 2 ^ 64 -> disjoint_from (if page_allowedb A (Z_to_bv 64 p) then [] else [(p, p + 4096)]) a k.
Proof.
  intros p a k slo shi Hin H1 H2 Hp0 Hp1 Hp2. destruct (page_allowedb A (Z_to_bv 64 p)) eqn:E; [exact I|].
  cbn [disjoint_from]. split; [|exact I]. destruct (Z_le_gt_dec (a + k) p) as [X|X]; [left; exact X|].
  destruct (Z_le_gt_dec (p + 4096) a) as [Y|Y]; [right; exact Y|]. exfalso.
  pose proof (page_meet p a (a + k) slo shi Hp0 H1 H2 ltac:(lia) ltac:(lia)) as (Q1 & Q2).
  rewrite (allowed_of_window A _ _ p Hin Q1 Q2 ltac:(lia)) in E. discriminate.
Qed.

Lemma dsj_win : forall a k slo shi, In (pg_dn slo, pg_up shi) A -> slo <= a -> a + k <= shi ->
  (shi <= shad P \/ shad (P + msz) <= slo) -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros a k slo shi Hin H1 H2 H3. pose proof rv_pages as ((R1 & R2) & R3 & (R4 & R5) & R6 & R7 & R8).
  assert (B8 : p_last P n + 4096 < 2 ^ 64) by (unfold K_LOW_SHADOW_hi, K_HIGH_SHADOW_hi in *; lia).
  assert (B0 : 0 <= p_first P) by (unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_lo in *; lia).
  unfold W_rev. apply dsj_app; [cbn [disjoint_from]; split; [lia | exact I]|].
  apply dsj_app; [apply (dsj_pad _ a k slo shi Hin H1 H2 R3 B0); lia | apply (dsj_pad _ a k slo shi Hin H1 H2 R6); lia].
Qed.

Lemma rv_prb_app : forall a k, l_PRB L <= a -> a + k <= l_PRB L + 0x2000011000 -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros a k H1 H2. apply rv_app.
  pose proof (g_grant Σ (geo_of_ART Σ m HA) (l_PRB L) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as (_ & _ & _ & G4 & _). lia.
Qed.

Lemma rv_prim_shad : forall a k, shad (l_SB L) <= a -> a + k <= shad (l_SB L + 2 ^ 37) -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros a k H1 H2. pose proof rv_pages as ((R1 & R2) & R3 & (R4 & R5) & R6 & R7 & _). pose proof rv_shad as (S1 & S2 & S3 & S4 & S5 & _).
  pose proof rv_map as (M1 & M2 & _ & _ & _ & _ & M7 & _).
  pose proof (rv_grant_apart (l_PRB L) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as Ap.
  pose proof (g_prb Σ (geo_of_ART Σ m HA)) as (P1 & P2 & P3).
  apply (dsj_within _ _ _ a k rv_within). unfold apart in Ap.
  apply Z.mod_divide in P3, R3, R6, M2, M7; try lia. destruct P3 as [q1 E1]. destruct R3 as [q2 E2]. destruct R6 as [q3 E3].
  destruct M2 as [q4 E4]. destruct M7 as [q5 E5].
  assert (D1 : shad (l_SB L) = q1 * 8192 + SHB) by (unfold shad; rewrite E1; replace (q1 * 2 ^ 16) with (q1 * 8192 * 8) by ring; rewrite Z.div_mul by lia; reflexivity).
  assert (D2 : shad (l_SB L + 2 ^ 37) = q1 * 8192 + 2 ^ 34 + SHB)
    by (unfold shad; rewrite E1; replace (q1 * 2 ^ 16 + 2 ^ 37) with ((q1 * 8192 + 2 ^ 34) * 8) by ring; rewrite Z.div_mul by lia; reflexivity).
  assert (D3 : shad P = q4 * 512 + SHB) by (unfold shad; rewrite E4; replace (q4 * 4096) with (q4 * 512 * 8) by ring; rewrite Z.div_mul by lia; reflexivity).
  assert (D4 : msz / 8 = q5 * 512) by (rewrite E5; replace (q5 * 4096) with (q5 * 512 * 8) by ring; apply Z.div_mul; lia).
  rewrite S2, D3, D4 in R4. rewrite D3 in R1, R2. rewrite D1 in H1. rewrite D2 in H2. rewrite E2 in *. rewrite E3 in *.
  clear - H1 H2 R1 R2 R4 Ap P1 P2 E1 E4 E5. unfold SHB in *. lia.
Qed.

Lemma rv_img : forall a k, 0x10000 <= a -> a + k <= SEGTOP_A -> disjoint_from [] a k -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros a k H1 H2 _. apply rv_app. unfold SEGTOP_A, K_LOW_SHADOW_lo in *. lia.
Qed.

Lemma rv_grant : forall i b gn a k, nth_error (startup_grants L) i = Some (b, gn) -> (i = 1 \/ i = 3 \/ i = 4 \/ i = 5)%nat ->
  b <= a -> a + k <= b + gn -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros i b gn a k Hi _ H1 H2. pose proof (g_grant Σ (geo_of_ART Σ m HA) b gn (nth_error_In _ _ Hi)) as (G1 & _ & _ & G4 & _).
  apply rv_app. lia.
Qed.

Lemma rv_T : forall a k, l_T L <= a -> a + k <= l_T L + 4096 -> disjoint_from [] a k -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros a k H1 H2 _. pose proof (g_grant Σ (geo_of_ART Σ m HA) (l_T L) 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (_ & _ & _ & G4 & _).
  apply rv_app. lia.
Qed.

Lemma rv_ris : forall a k, RIS_of (l_SB L) <= a -> a + k <= RIS_of (l_SB L) + 4096 -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros a k H1 H2. pose proof (fk_prb Σ (geo_of_ART Σ m HA)) as (X1 & X2 & X3 & X4 & X5). unfold RIS_of in *.
  apply rv_prb_app; lia.
Qed.

Lemma rv_fa : forall c a k, 1 <= c <= 31 -> ~ In c [] -> fa (l_SB L) c <= a -> a + k <= fa (l_SB L) c + kFaCap -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros c a k Hc _ H1 H2. pose proof (fk_prb Σ (geo_of_ART Σ m HA)) as (X1 & X2 & X3 & X4 & X5). unfold fa, rb, kFaCap in *.
  apply rv_prb_app; lia.
Qed.

Lemma rv_slot : forall c i st a k, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> ~ In (c, i) [] ->
  p_abeg (l_SB L) c i <= a -> a + k <= p_abeg (l_SB L) c i + ClassSize c -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros c i st a k Hc Hi _ H1 H2. pose proof (fk_prb Σ (geo_of_ART Σ m HA)) as (X1 & X2 & X3 & X4 & X5).
  pose proof (fk_slot Σ (geo_of_ART Σ m HA) c i st Hc Hi) as (Y1 & Y2 & Y3 & Y4). unfold rb, kUserCap in *.
  apply rv_prb_app; lia.
Qed.

Lemma rv_shad_slot : forall c i st a k, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> ~ In (c, i) [] ->
  shad (p_abeg (l_SB L) c i) <= a -> a + k <= shad (p_abeg (l_SB L) c i + ClassSize c) -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros c i st a k Hc Hi _ H1 H2.
  pose proof (fk_slot Σ (geo_of_ART Σ m HA) c i st Hc Hi) as (Y1 & Y2 & Y3 & Y4). unfold rb, kUserCap in *.
  apply rv_prim_shad; [eapply Z.le_trans; [apply (fk_shad_mono (l_SB L) (p_abeg (l_SB L) c i)); lia | exact H1]|].
  eapply Z.le_trans; [exact H2|]. apply fk_shad_mono. lia.
Qed.

Lemma rv_shad_reg : forall c a k, 1 <= c <= 31 -> ~ In c [] ->
  shad (rb (l_SB L) c + ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) <= a -> a + k <= shad (rb (l_SB L) c + 2 ^ 32) ->
  disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros c a k Hc _ H1 H2. pose proof (ClassSize_range c Hc) as (C1 & _).
  apply rv_prim_shad; [eapply Z.le_trans; [|exact H1]; apply fk_shad_mono; unfold rb; lia|].
  eapply Z.le_trans; [exact H2|]. apply fk_shad_mono. unfold rb. lia.
Qed.

Lemma rv_sec_app : forall k s, nth_error (sec Σ) k = Some s ->
  (s_mb s + smsz (s_n s) <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= s_mb s) /\ 0 < s_mb s /\ 0 <= smsz (s_n s).
Proof using HA.
  intros k s Hk. pose proof (ART_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
  pose proof (proj1 (Forall_forall _ _) HSF s (nth_error_In _ _ Hk)) as (_ & (G1 & _ & G3 & G4 & _) & _).
  pose proof (fk_map Σ (geo_of_ART Σ m HA) k s Hk) as (Hn1 & _ & _ & _ & _ & _ & _ & Hr & Hu & _). split; [exact G4|]. lia.
Qed.

Lemma rv_secmap : forall k s a k', nth_error (sec Σ) k = Some s -> ~ In k [] -> s_mb s <= a -> a + k' <= s_mb s + smsz (s_n s) ->
  disjoint_from (W_rev Σ P n) a k'.
Proof using HA HG Hn.
  intros k s a k' Hk _ H1 H2. pose proof (rv_sec_app k s Hk) as (X & _). apply rv_app. lia.
Qed.

Lemma in_allow_main : forall w, In w (allow_main L) -> In w A.
Proof. intros w Hw. unfold rtA_allow. apply in_or_app. right. apply in_or_app. right. exact Hw. Qed.

Lemma rv_schunk : forall k s, nth_error (sec Σ) k = Some s -> schunk_avoid (W_rev Σ P n) s.
Proof using HA HG Hn.
  intros k s Hk. pose proof (fk_map Σ (geo_of_ART Σ m HA) k s Hk) as (Hn1 & G1 & G3 & G5 & Hp & _ & _ & Hroom & Hu & _).
  pose proof (rv_sec_app k s Hk) as (X & _ & _).
  assert (Hin : In (pg_dn (shad (s_mb s)), pg_up (shad (s_mb s + smsz (s_n s)))) A).
  { pose proof (ART_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & _ & _ & HG3).
    unfold rtA_allow. apply in_or_app. left. exact (proj1 (Forall_forall _ _) HG3 s (nth_error_In _ _ Hk)). }
  assert (Hap : apart P msz (s_mb s) (smsz (s_n s))).
  { destruct HG as (_ & Hap). pose proof (proj1 (Forall_forall _ _) Hap (secmap s) ltac:(unfold rt_maps; apply in_or_app; left;
      apply in_map; apply (proj1 (in_rev (sec Σ) s)); exact (nth_error_In _ _ Hk))) as Y.
    unfold secmap in Y. cbn [fst snd] in Y. pose proof (fk_aceil Σ (geo_of_ART Σ m HA)) as (_ & Z1).
    rewrite !unsigned_lit in Y by lia. exact Y. }
  pose proof rv_map as (M1 & _ & M3 & _).
  assert (Hsh : shad (s_mb s + smsz (s_n s)) <= shad P \/ shad (P + msz) <= shad (s_mb s)).
  { unfold apart in Hap. destruct Hap as [Y|Y]; [right | left]; apply fk_shad_mono; lia. }
  assert (SH : forall a k', shad (s_mb s) <= a -> a + k' <= shad (s_mb s + smsz (s_n s)) -> disjoint_from (W_rev Σ P n) a k')
    by (intros a k' H1 H2; exact (dsj_win a k' _ _ Hin H1 H2 Hsh)).
  assert (Hu8 : 0 <= ru8 (s_n s)) by lia.
  unfold schunk_avoid.
  split; [apply (rv_secmap k s); [exact Hk | intros [] | lia | lia]|].
  split; [apply (rv_secmap k s); [exact Hk | intros [] | lia | lia]|].
  split; [apply (rv_secmap k s); [exact Hk | intros [] | lia | destruct (s_quar s); lia]|].
  pose proof (fk_shad_le2 (s_mb s) 6144 ltac:(lia) ltac:(lia)) as E1. change (6144 / 8) with 768 in E1.
  pose proof (fk_shad_le2 (s_mb s + 6144) (ru8 (s_n s)) ltac:(lia) Hu8) as E2.
  pose proof (fk_shad_le2 (s_mb s + 6144 + ru8 (s_n s)) (smsz (s_n s) - 6144 - ru8 (s_n s)) ltac:(lia) ltac:(lia)) as E3.
  replace (s_mb s + 6144 + ru8 (s_n s) + (smsz (s_n s) - 6144 - ru8 (s_n s))) with (s_mb s + smsz (s_n s)) in E3 by ring.
  assert (0 <= (smsz (s_n s) - 6144 - ru8 (s_n s)) / 8) by (apply Z.div_pos; lia). assert (0 <= ru8 (s_n s) / 8) by (apply Z.div_pos; lia).
  pose proof (fk_shad_mono (s_mb s + 6144 + ru8 (s_n s)) (s_mb s + smsz (s_n s)) ltac:(lia)) as E4.
  pose proof (fk_shad_mono (s_mb s) (s_mb s + 6144) ltac:(lia)) as E5.
  pose proof (fk_shad_mono (s_mb s + 6144) (s_mb s + 6144 + ru8 (s_n s)) ltac:(lia)) as E6.
  replace (s_mb s + 4096 + 2048) with (s_mb s + 6144) by ring.
  split; [change ((4096 + 2048) / 8) with 768; apply SH; [lia | rewrite Z.max_r by lia; lia]|].
  split.
  - apply SH; [lia|]. destruct (s_quar s); [rewrite fdrun_lenZ by (apply Z.div_pos; lia) | rewrite (fl_ushadow_len (s_n s)) by lia]; lia.
  - apply SH; [lia | ]. replace (smsz (s_n s) - 4096 - 2048 - ru8 (s_n s)) with (smsz (s_n s) - 6144 - ru8 (s_n s)) by ring.
    rewrite Z.max_r by (apply Z.div_pos; lia). lia.
Qed.

Lemma rv_fsb : forall a k, l_FSB L <= a -> a + k <= l_FSB L + 0xb09000 -> disjoint_from (W_rev Σ P n) a k.
Proof using HA HG Hn.
  intros a k H1 H2. exact (rv_grant 5 (l_FSB L) 0xb09000 a k eq_refl ltac:(lia) H1 H2).
Qed.

Lemma rv_fshad : forall f k, l_FSB L <= f -> f + k <= l_FSB L + 0xb09000 -> 0 <= k ->
  disjoint_from (W_rev Σ P n) (shad f) (k / 8).
Proof using HA HG Hn.
  intros f k H1 H2 Hk. pose proof (rv_grant_apart (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as Ap.
  pose proof (g_grant Σ (geo_of_ART Σ m HA) (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & _).
  pose proof rv_map as (M1 & _).
  apply (dsj_win _ _ (shad (l_FSB L)) (shad (l_FSB L + 0xb09000))).
  - apply in_allow_main. unfold allow_main. repeat (first [left; reflexivity | right]).
  - apply fk_shad_mono. lia.
  - pose proof (fk_shad_le2 f k ltac:(lia) Hk) as E. pose proof (fk_shad_mono (f + k) (l_FSB L + 0xb09000) ltac:(lia)). lia.
  - unfold apart in Ap. destruct Ap as [Y|Y]; [right | left]; apply fk_shad_mono; lia.
Qed.

Lemma rv_fs_cls : forall k, (k = 0 \/ k = 2 \/ k = 1)%nat -> fs_cls_avoid (W_rev Σ P n) (l_FSB L) (Z.of_nat k) (fs_of Σ k).
Proof using HA HG Hn.
  intros k Hk. pose proof (geo_of_ART Σ m HA) as HGo. pose proof HGo as (_ & _ & _ & HF). destruct HF as (F0 & F2 & F4 & _).
  assert (Hwf : flags_ok (Z.of_nat k) (fss_flags (fs_of Σ k))) by (destruct Hk as [ -> | [ -> | -> ] ]; [exact (proj1 F0) | exact (proj1 F2) | exact (proj1 F4)]).
  destruct Hwf as [Hlen _].
  assert (Hc : Z.of_nat k = 0 \/ Z.of_nat k = 2 \/ Z.of_nat k = 1) by (destruct Hk as [ -> | [ -> | -> ] ]; cbn; lia).
  pose proof (fl_flags_range _ Hc) as (R1 & R2).
  unfold fs_cls_avoid. split; [apply rv_fsb; destruct Hc as [ -> | [ -> | -> ] ]; lia|]. split.
  - rewrite Hlen. apply rv_fsb; unfold fl_base; lia.
  - intros p Hp _. pose proof (frame_addr_range (l_FSB L) (Z.of_nat k) p Hc Hp) as (A1 & A2). unfold kFakeStackSize in A2.
    assert (Hfz : 0 < fsz (Z.of_nat k)) by (unfold fsz; destruct Hc as [ -> | [ -> | -> ] ]; cbn; lia).
    split; [apply rv_fsb; lia|]. apply rv_fshad; lia.
Qed.

Lemma rv_fs : fs_avoid (W_rev Σ P n) Σ.
Proof using HA HG Hn.
  pose proof (geo_of_ART Σ m HA) as HGo.
  pose proof (g_grant Σ HGo (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & _).
  unfold fs_avoid. split; [apply rv_fsb; lia|].
  split; [exact (rv_fs_cls 0%nat ltac:(lia))|]. split; [exact (rv_fs_cls 2%nat ltac:(lia))|]. split; [exact (rv_fs_cls 1%nat ltac:(lia))|].
  split.
  { apply Forall_forall. intros r Hr. apply rv_app. left.
      unfold fs_lits in Hr; repeat (destruct Hr as [<-|Hr]; [cbn [fst snd]; unfold tpA, g_real_tls_get_addr, g_dtv_ptr, g_dtv1,
      g_got_common_flags, g_intercept_tls_get_addr, g_got_verbosity, g_current_verbosity, g_tls_index, g_got_dtls_off, g_tls_dtls,
      K_LOW_SHADOW_lo; lia|]); destruct Hr. }
  split; [apply (rv_grant 4 (l_DTV L) 4096); [reflexivity | lia | lia | lia]|].
  split; [apply rv_T; [lia | lia | exact I]|].
  apply Forall_forall. intros [f k] Hin. cbn [fst snd]. destruct (g_frame Σ HGo f k Hin) as (X1 & X2 & X3). apply rv_fsb; lia.
Qed.

Lemma rv_shadow : shadow_avoid (W_rev Σ P n) L.
Proof using HA HG Hn.
  pose proof (fk_aceil Σ (geo_of_ART Σ m HA)) as (X1 & X2). pose proof rv_map as (M1 & M2 & M3 & M4 & M5 & _).
  split.
  - apply (dsj_win _ _ (shad (l_ACEIL L)) (shad (2 ^ 47))).
    + apply in_allow_main. unfold allow_main. repeat (first [left; reflexivity | right]).
    + lia.
    + pose proof (fk_shad_le2 (l_ACEIL L) (2 ^ 47 - l_ACEIL L) ltac:(unfold SHB in *; lia) ltac:(lia)) as E.
      replace (l_ACEIL L + (2 ^ 47 - l_ACEIL L)) with (2 ^ 47) in E by ring. rewrite Z.max_r by (apply Z.div_pos; lia). lia.
    + right. apply fk_shad_mono. lia.
  - apply Forall_forall. intros r Hr.
    assert (Hlh : 0x10000 <= fst r /\ fst r < snd r /\ snd r <= 0x623cf8) by (unfold CS_ACC in Hr; repeat (destruct Hr as [Hr|Hr]; [subst r; cbn; lia|]); destruct Hr).
    apply (dsj_win _ _ (shad 0x10000) (shad SEGTOP_A)).
    + apply in_allow_main. unfold allow_main. repeat (first [left; reflexivity | right]).
    + apply fk_shad_mono; lia.
    + assert ((snd r - 1) / 8 < 804864) by (apply Z.div_lt_upper_bound; lia).
      assert (shad (snd r - 1) + 1 <= shad SEGTOP_A) by (unfold shad, SEGTOP_A; change (0x624000 / 8) with 804864; lia). lia.
    + left. apply fk_shad_mono. lia.
Qed.

Lemma dsj_nil_all : forall l : list (Z * Z), Forall (fun r => disjoint_from [] (fst r) (snd r)) l.
Proof. intros l. apply Forall_forall. intros r _. exact I. Qed.

Theorem rev_avoid : art_avoid (W_rev Σ P n) Σ.
Proof using HA HG Hn.
  pose proof (geo_of_ART Σ m HA) as HGo.
  split.
  { apply Forall_forall. intros r Hr. apply rv_app.
    destruct (consts_rngs_kind L r Hr) as [Hl|[(H1 & H2)|[Er|(H1 & H2)]]].
    - left. unfold CONSTS_LITS in Hl. repeat (destruct Hl as [<-|Hl]; [cbn [fst snd]; unfold K_LOW_SHADOW_lo; lia|]). destruct Hl.
    - pose proof (g_grant Σ HGo (l_T L) 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (_ & _ & _ & G4 & _). lia.
    - rewrite Er. cbn [fst snd].
      pose proof (g_grant Σ HGo (l_T L) 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (_ & _ & _ & G4 & _). lia.
    - pose proof (g_grant Σ HGo (l_TCX L) 0x10000 ltac:(unfold startup_grants; right; right; right; left; reflexivity)) as (_ & _ & _ & G4 & _). lia. }
  split.
  { intros c Hc. split.
    - exact (kv_reg Σ (W_rev Σ P n) [] HGo (ris_of_whole (l_SB L) (W_rev Σ P n) [] rv_ris) rv_fa rv_shad_reg c Hc (fun X => X)).
    - exact (kv_pclass Σ (W_rev Σ P n) [] rv_T c Hc I). }
  split; [intros c i st Hc Hi; exact (kv_pchunk Σ (W_rev Σ P n) [] HGo rv_slot rv_shad_slot c i st Hc Hi (fun X => X))|].
  split; [exact rv_schunk|].
  split; [exact (kv_sec Σ (W_rev Σ P n) [] HGo rv_img rv_grant (dsj_nil_all _))|].
  split.
  { apply (kv_quar Σ (W_rev Σ P n) [] [] [] HGo rv_img rv_T rv_slot I (dsj_nil_all _) (fun _ _ X => X)).
    pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & HQw & _). exact (proj1 (proj2 (proj2 HQw))). }
  split.
  { apply (kv_dep Σ (W_rev Σ P n) [] rv_img (dsj_nil_all _)).
    intros i b gn a k Hi _ H1 H2. pose proof (g_grant Σ HGo b gn (nth_error_In _ _ Hi)) as (_ & _ & _ & G4 & _). apply rv_app. lia. }
  split; [exact rv_fs|].
  split; [exact (kv_ia (W_rev Σ P n) [] rv_img (dsj_nil_all _))|].
  exact rv_shadow.
Qed.
End Rev.
