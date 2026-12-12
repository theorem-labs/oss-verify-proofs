(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* reloc-zl14g5 3cb6ceb057c96822bc5a4eefa3ade7c3 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio-plain) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Startup_glue Zh_kit Z_kit Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_dinit_kit () := KReplay.lz_vm "#$,`I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty<3na!tx$!tU<Z00C56Stdlib6ZArith6BinInt1Z2le!u7>Z01!s`<3add!sC<6of_natC!u&;6length!uJ25Logic2eq!u#>6to!t$17Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!w@%C4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P;Z_dinit_kit3ole!t+~orc!w%?NReflexive_partial_app!w&>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!y;E<eq_R!sU=!t4,?eq!u8&!t`;!t%38symmetry!tTIS!sT%ic!x}~sub!}H34Znat5Z2Nat2id!sD9Nat2Z9is_nonnegK!~m;!#6l$1I4!sk&9micromega:ZM!s1';!t$%!uO$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#9Z<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!v{<8B!uI&C!yL@CZ!sT$Checker_soundK!#9m:1!wr=bool!#>'-!sF81!tZA=!tZ0C!zb<4findC!ts76eq_!sB$!#:2Pbytes_le_to_Z!#3,|:sub_!#=p$!uS6;Zify!#4f%;rew_iff_rev!#>C2Peano2le00!uy23Nat!#?\?3max!tGB5mkrel!#4\=6inj_le!smB6mkapp2!sn+5!sm$8!u1$Na!tx<!t6-7inj_add!t~Eapp!sK68ZifyInst@!#BI$_!#AN$_eq!v=<8max_spec!#BU8or!#Dt-!s@-3and!#Dq?t!#8#A2K!{}@!#8#/2!#4'C5Psatz06!sOK!#43<3nat!sEC1!u2N1!#:3?3!sD@!#85F6!sJF5!sJF3!#8/H!#8yE3!#L%F1!#3xp6Zh_kitA!#H7/_inv!#5/|9!t2%orcC:!t2{6Recast:r!s,$_len!#NW?2!tX~!tX%;!tX,!#9&o3Lib4Step8rw_cells!t+s5Image5psegsI!t&sCells4cell00K!t'~5!#>?78!#>?$_r!{S}7cb_subZ!#:8A7!#=Y%!tu87iff_sym!#;GBiff!#7mJ4!#4<=3Pol!#D{-!|>63!#43w?!{%'_!|;%!w\~dsD_raw!t0}2j!t'qZ<DeflateState<ds_of_orac!#W_~2jpK!#@R;1!#@m74True!#IQ3!sB/1C!~Fx8!yP%wf!#3M~1!t'~02C!#dN?7Z_to_bv!ym~>ds_lit_bufsize!t8~;ds_sym_next!t5~:!t5&end!t4~:ds_opt_len!t4~=ds_static!t7~!uE'match!#eHq!t419ds_insert!|b~!#:Gq!u85bi_buf!|7~;!t3%valid!ys~=ds_high_wat!#gD-!#O'2app!#7er3Mem3le4!uTq6ZIface8init_u32!u+z8!u+~u64!u+z2!u+~u16!t+x7swrap32!zZ,5Lists7ListDef6repeat!#O/~ecast9sub_zeroZ!#Jq8!#_n$fl!#IgA3inj!#\w>7Inj_Z!#b>~;concat_sub!#PBs3Tac7sum_na!#I<}>!u8-_eq!vm+!y/%4List9app_nil!#OI~7le2_orc!t0~le4!t0~kit9!t0&_s!u<~le8!u<s!#>-+;!#Iv$bytes".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Definition orc (junk : list byte) (i : Z) : Z := bv_unsigned (nth (Z.to_nat i) junk b0).

Lemma orc_range : forall junk i, 0 <= orc junk i < 256.
Proof. intros junk i. unfold orc. pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R. Qed.

Definition sub (junk : list byte) (off n : nat) : list byte := firstn n (skipn off junk).

Lemma sub_length : forall junk off n, (off + n <= length junk)%nat -> length (sub junk off n) = n.
Proof. intros junk off n H. unfold sub. rewrite length_firstn, length_skipn. lia. Qed.

Lemma sub_S : forall junk off n, (off < length junk)%nat -> sub junk off (S n) = nth off junk b0 :: sub junk (S off) n.
Proof.
  intros junk off n H. unfold sub.
  assert (E : skipn off junk = nth off junk b0 :: skipn (S off) junk).
  { revert off H. induction junk as [|x junk IH]; intros off H; cbn [length] in H; [lia|].
    destruct off as [|off]; [reflexivity|]. cbn [skipn nth]. apply IH. lia. }
  rewrite E. reflexivity.
Qed.

Lemma sub_app : forall junk off n k, sub junk off n ++ sub junk (off + n) k = sub junk off (n + k).
Proof.
  intros junk off n k. unfold sub. replace (off + n)%nat with (n + off)%nat by lia. rewrite <- (skipn_skipn n off junk).
  generalize (skipn off junk) as l. intros l. revert l. induction n as [|n IH]; intros l; [reflexivity|].
  destruct l as [|x l]; cbn [skipn firstn Nat.add app].
  - rewrite !firstn_nil. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma sub_all : forall junk, sub junk 0 (length junk) = junk.
Proof. intros junk. unfold sub. cbn [skipn]. apply firstn_all. Qed.

Fixpoint concat_subs (junk : list byte) (off : Z) (sizes : list nat) : list byte :=
  match sizes with [] => [] | n :: r => sub junk (Z.to_nat off) n ++ concat_subs junk (off + Z.of_nat n) r end.

Lemma concat_subs_eq : forall junk sizes off, 0 <= off -> concat_subs junk off sizes = sub junk (Z.to_nat off) (sum_nat sizes).
Proof.
  intros junk sizes. induction sizes as [|n r IH]; intros off H0; cbn [concat_subs sum_nat].
  - unfold sub. reflexivity.
  - rewrite IH by lia. replace (Z.to_nat (off + Z.of_nat n)) with (Z.to_nat off + n)%nat by lia. apply sub_app.
Qed.

Fixpoint ole (g : Z -> Z) (b : Z) (n : nat) : Z :=
  match n with O => 0 | S n' => g b + 256 * ole g (b + 1) n' end.

Lemma ole_nonneg : forall g, (forall i, 0 <= g i < 256) -> forall n b, 0 <= ole g b n.
Proof. intros g Hg n. induction n as [|n IH]; intros b; cbn [ole]; [lia|]. specialize (IH (b + 1)). specialize (Hg b). lia. Qed.

Lemma ole_app : forall g n k b, ole g b (n + k) = ole g b n + 256 ^ Z.of_nat n * ole g (b + Z.of_nat n) k.
Proof.
  intros g n. induction n as [|n IH]; intros k b.
  - cbn [Nat.add ole]. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. cbn. lia.
  - cbn [Nat.add ole]. rewrite IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (b + 1 + Z.of_nat n) with (b + Z.succ (Z.of_nat n)) by lia. ring.
Qed.

Lemma bytes_orc : forall junk n off, (off + n <= length junk)%nat ->
  bytes_le_to_Z (sub junk off n) = ole (orc junk) (Z.of_nat off) n.
Proof.
  intros junk n. induction n as [|n IH]; intros off H.
  - reflexivity.
  - rewrite sub_S by lia. cbn [bytes_le_to_Z ole]. rewrite IH by lia.
    rewrite lor_shiftl8_add.
    + change (orc junk (Z.of_nat off)) with (bv_unsigned (nth (Z.to_nat (Z.of_nat off)) junk b0)).
      rewrite Nat2Z.id. replace (Z.of_nat off + 1) with (Z.of_nat (S off)) by lia. reflexivity.
    + pose proof (bv_unsigned_in_range 8 (nth off junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R.
    + apply ole_nonneg. apply orc_range.
Qed.

Lemma le_ole : forall junk n off, 0 <= off -> off + Z.of_nat n <= Z.of_nat (length junk) ->
  Z_to_le_bytes n (ole (orc junk) off n) = sub junk (Z.to_nat off) n.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_dinit_kit ()) [] "##Ndp%1p%2p'2g0000S10g000Pg0013g001QS11Q!s%$g0026S12O1O1S13O1!s/%4O1S15g002[S16g003:S17g003XS18g0044S19f0O2S1:Q!s8%RS1;f1g004oS1<f2O1O2Q1<g005OS1=Q14f3O!s<$g005oS1>Q17!sG%6IS1?f!tS&@f2O3g006iS1AQ15Q1>Q15O1S1Bg007c!s3&Cg008SS1Df4g009PS1Eg00:nS1Ff5O1f3f4O3S1GO2Q1Df4Q1EQ!s@%Q1<Q1?f!ub$S1H!sM%I!td$<LS1JQ16!tg$5i201zpB1120S1K!tU$6O1g00=GS1L!sJ%!s<$7O1Q1BO4S1MQ1Dg00=nS1N!sn$KpB1!wH$OQ1L!s8%!so'Q1MO4S1Pg00>[S1QQ1OQ!s4$?QS1R!sR'MQ1R!t9'Bg00@HS1S!uy$O4O4S1TO3Q1DO4!u|$A7S1UQ16f4O2S1VQ1GQ1IQ1J!sg$7!tY%!s2$6Q17i211n!uU$1i221b!s1$2S1W!uJ%!sW+O1S1XQ!ug&6!s=%121!up,L!vP'!uN'!s?%O4S1YO4S1Z!wB$N!tS1W!v7'[!t%'!sA,Q1XQ1ZO4S1\Q1QQ1[Q1\!u}'!sL/Z!s;'!td/YQ!v[&7!tp,S!t_&!s$$3Q1EO4!x{+U!s}1!s<$O2f3Q1Hg00AcS1]!sr-g00BNS1^!t#&Hf3f0O6f4f4Q1VO>O;g00C=S1_f5!y{&!yv%`Q1`!t:$5Q1`O2S1aO9i235lemmapB0123g00D[f2g00E9S1bf3O1Q18Q19Q1<!zl$2S1cQ1bQ!|Z%5O2S1dO1S1e!sM+Q1d!sN%fQ!}d$E^S1gg00F>S1hO1Q10Q1h!u;$FjS1iQ17f!}E%GHS1j!uW'GfS1kg00HJS1l!s;'I5S1mg00ITS1nQ1ng00J4S1og00JTS1pQ!sQ&Q1mQ!sG$Q!sB$K8S1q!t[%Kc!vf$9O2S1rg00LFS1sg00LmS1t!sA$2O2S1uO4g00MPS1vO7S1wg00N0S1xQ1nO1Q1wO8g00NR!t>,oO2S1yg00O4f0!v^$OfS1zg00P@S1{g00P`S1|O2!x2${g00Q@f0f2O2Q1|O3dg00Ql!ti%f1O3O4S1}i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x7$7!sr$:!w[%f1O2!yq%!z^$7f0f5f4O2i287__arith!si$8i295cstr0!s5$9i2:4cstr!s4$:!wj$RK!vf%RgS1~Q1_f4Q!#63$f3O3S20O1!zf'5Q1Df4f0O2Q1`O3!td$0!}U%!yS%Q20O2f3O3Q!#6`%BQ1C!#5}%~Q1`O1S21O2Q1D!sV&!zr$22Q!s<%!#51+121S23Q1PQ1QQ!s/&!#4@$f4Q22Q1]!sQ$!~w'^!s-%22!tl$6Q21Q2!}9'21O2O:Q!|8&aO9!{|+Sd!ua-g00UIg00V4S24g00VN!u|,2S25!|+&4O2S26O2!wL$;g00VeS2!xQ$2O2S28!|b,2!|G$26O1S!w/&WB!#3F%24!|b$8g00WgQ25Q29g00XI!sE$6!#3k&7!w]%Xo!sS$!s%%;g00YO!th&Q28g00Z2!#4Y'!s%$?Q17f0i2;1x!u`$;!s_$7Q!tt%0O2!s<%g00ZWf2f2Q1zQ17f2O2O<f3!u6&!s;%!uC+OBQ26Q2:!s=&2:O2O<Q!#3R&cQ1eQ1fg00[DQ19f4!ud$[fS!t4$\@S2<g00\[S2=!sE&!#8X%!ta%!vq$>f4O3O2Q2<Q18f4!~,$!sL'>Q19O3O2O2!sX&5O2Q17p-0p-0!vI+!vL%]7S2?Q1hg00]WS2@g00^CS2A!sD%^lS2B!s1%_US2CQ!s%$g00`4S2DO1O1S2E!x+%FQ!s[$Q!sV$Q2EO2S2G!s:1CQ!sZ$2!s6'DO2S2HO3O3O3g00`SS2IO2Q!t^$Q2@!sc'!t$+GQ!sT%Q!sM$1gQ1hO1!s7$!#6N+a?S2J!sT$!#<[$iQ17f4O2f2g00a]!#9v%f1!s@&3O2O4Q!#6q%Q1k!#6<9b;!s?;_S2K!sB:cCS2L!sB7f6O6Q!#7P8Q1q!u,$ug00cgS2MQ!#79%!|c$NO4Q1vO7O7Q!tD9Q!t?:7!t?EQ2MQ1r!t/+O7Q!#89'!v48!sv@g00dNS2O!wO$N!u:'1Q12!yC%PO3Q1s!s>%g00e!s@,Q!tP&!tL_Q1rQ1sQ!vM+!sr,!s[?!t|%1uQ!tl'!tZ+O8O8O8Q1yQ1}!#:#$!#9s$!#9j$!#9b$i2<4__x!#33$<i2=4__x!#8@$=i2>4__x4!s4$>i2?4__p!#:B$?i2@4__p!s^%@!}Y5Q2;Q2<f4!~:%f0f3!~U&f!#Fq%f0!~L,18Q1;f4f2O2f3!s6&!~\&!s@$3!{p$5!#;P,!s+/12!#CB$<!s+$=!s+$>!s+$?!s+$@f0Q18f!#>y$Q!#4J$7O2f7Q1<!#8<%9O2O1Q1<f8O1f1f2f5f6O9!#<G&A2z1!s2$Ai2B2H!s2%B!#<V$!#<N%4S2RO4g00eVQ20!#L$$EQ1Ff4O1Q1@f!#30$g=f4f3!#7|'RO4O6O2i2C1H!vf$Ci2D2H0!s2$Di2E3off!s3$E!s+$1i2F4junk!s4$Fo").
Qed.

Section Init.
Variable g : Z -> Z.
Hypothesis Hg : forall i, 0 <= g i < 256.

Lemma wrap8_g : forall i, wrap8 (g i) = g i.
Proof. intros i. rewrite wrap8_mod. change (2^8) with 256. apply Z.mod_small. apply Hg. Qed.

Lemma init_u8_ole : forall b i, init_u8 g b i = ole g (b + i) 1.
Proof. intros b i. unfold init_u8. cbn [ole]. rewrite wrap8_g. lia. Qed.

Lemma init_u16_ole : forall b i, init_u16 g b i = ole g (b + 2 * i) 2.
Proof. intros b i. unfold init_u16. cbn [ole]. rewrite !wrap8_g. lia. Qed.

Lemma init_u32_ole : forall b i, init_u32 g b i = ole g (b + 4 * i) 4.
Proof.
  intros b i. unfold init_u32. rewrite !init_u16_ole. change 4%nat with (2 + 2)%nat. rewrite ole_app.
  change (256 ^ Z.of_nat 2) with 65536. change (Z.of_nat 2) with 2.
  replace (b + 2 * (2 * i)) with (b + 4 * i) by lia. replace (b + 2 * (2 * i + 1)) with (b + 4 * i + 2) by lia. reflexivity.
Qed.

Lemma init_u64_ole : forall b i, init_u64 g b i = ole g (b + 8 * i) 8.
Proof.
  intros b i. unfold init_u64. rewrite !init_u32_ole. change 8%nat with (4 + 4)%nat. rewrite ole_app.
  change (256 ^ Z.of_nat 4) with 4294967296. change (Z.of_nat 4) with 4.
  replace (b + 4 * (2 * i)) with (b + 8 * i) by lia. replace (b + 4 * (2 * i + 1)) with (b + 8 * i + 4) by lia. reflexivity.
Qed.
End Init.

Lemma le8_Z : forall v, le8 (wz v) = Z_to_le_bytes 8 v.
Proof. intros v. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le4_Z : forall v, le4 (wz v) = Z_to_le_bytes 4 v.
Proof. intros v. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le2_Z : forall v, le2 (wz v) = Z_to_le_bytes 2 v.
Proof. intros v. unfold le2. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le1_Z : forall v, [Z_to_bv 8 v] = Z_to_le_bytes 1 v.
Proof. reflexivity. Qed.

Lemma swrap32_le : forall v, Z_to_le_bytes 4 (swrap32 v) = Z_to_le_bytes 4 v.
Proof.
  intros v. rewrite <- (Z_to_le_bytes_mod 4 (swrap32 v) 32), <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia). f_equal.
  unfold swrap32, two31. rewrite wrap32_mod.
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.
Lemma swrap64_le : forall v, Z_to_le_bytes 8 (swrap64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- (Z_to_le_bytes_mod 8 (swrap64 v) 64), <- (Z_to_le_bytes_mod 8 v 64) by (cbn; lia). f_equal.
  unfold swrap64, two63. rewrite wrap64_mod.
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Local Transparent zseq.
Section Cells.
Variable junk : list byte.
Local Notation g := (orc junk).
Local Notation LEN := (Z.of_nat (length junk)).

Lemma le1_orc : forall off, 0 <= off -> off + 1 <= LEN -> [Z_to_bv 8 (init_u8 g off 0)] = sub junk (Z.to_nat off) 1.
Proof. intros off H0 H. rewrite le1_Z, (init_u8_ole g (orc_range junk)), Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le2_orc : forall off, 0 <= off -> off + 2 <= LEN -> le2 (wz (init_u16 g off 0)) = sub junk (Z.to_nat off) 2.
Proof. intros off H0 H. rewrite le2_Z, (init_u16_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le4_orc : forall off, 0 <= off -> off + 4 <= LEN -> le4 (wz (init_u32 g off 0)) = sub junk (Z.to_nat off) 4.
Proof. intros off H0 H. rewrite le4_Z, (init_u32_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le4_orc_s : forall off, 0 <= off -> off + 4 <= LEN -> le4 (wz (swrap32 (init_u32 g off 0))) = sub junk (Z.to_nat off) 4.
Proof. intros off H0 H. rewrite le4_Z, swrap32_le, <- le4_Z. apply le4_orc; assumption. Qed.
Lemma le8_orc : forall off, 0 <= off -> off + 8 <= LEN -> le8 (wz (init_u64 g off 0)) = sub junk (Z.to_nat off) 8.
Proof. intros off H0 H. rewrite le8_Z, (init_u64_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le8_orc_s : forall off, 0 <= off -> off + 8 <= LEN -> le8 (wz (swrap64 (init_u64 g off 0))) = sub junk (Z.to_nat off) 8.
Proof. intros off H0 H. rewrite le8_Z, swrap64_le, <- le8_Z. apply le8_orc; assumption. Qed.

Definition jw (off : Z) : word := wz (init_u64 g off 0).
Definition jp (off : Z) (n : nat) : list byte := sub junk (Z.to_nat off) n.

Lemma u8_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = g (off + i)) ->
  map (fun i => Z_to_bv 8 (f i)) (map Z.of_nat (seq s n)) = sub junk (Z.to_nat off + s) n.
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map]. rewrite sub_S by lia. f_equal.
  - rewrite Hf by lia. unfold orc. replace (Z.to_nat (off + Z.of_nat s)) with (Z.to_nat off + s)%nat by lia.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
  - replace (S (Z.to_nat off + s)) with (Z.to_nat off + S s)%nat by lia. apply IH; [exact H0| lia|]. intros i Hi. apply Hf. lia.
Qed.

Lemma av8_orc : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = g (off + i)) ->
  av8 a n = sub junk (Z.to_nat off) (Z.to_nat n).
Proof.
  intros a off n H0 Hn H Hf. unfold av8, zseq.
  rewrite (u8_map_seq (arr_get a) off (Z.to_nat n) 0) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  rewrite Nat.add_0_r. reflexivity.
Qed.

Lemma u16_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + 2 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = ole g (off + 2 * i) 2) ->
  u16s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 2 * s) (2 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite le2_Z, le_ole by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 2 * Z.of_nat s)) with (Z.to_nat off + 2 * s)%nat by lia.
  replace (Z.to_nat off + 2 * S s)%nat with (Z.to_nat off + 2 * s + 2)%nat by lia.
  rewrite sub_app. f_equal. lia.
Qed.

Lemma av16_orc : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + 2 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = ole g (off + 2 * i) 2) ->
  u16s (av16 a n) = sub junk (Z.to_nat off) (Z.to_nat (2 * n)).
Proof.
  intros a off n H0 Hn H Hf. unfold av16, zseq.
  rewrite (u16_map_seq (arr_get a) off (Z.to_nat n) 0) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  f_equal; lia.
Qed.

Lemma avct_orc : forall (fc dl : arr) off n, 0 <= off -> 0 <= n -> off + 4 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get fc i = ole g (off + 4 * i) 2) ->
  (forall i, 0 <= i < n -> arr_get dl i = ole g (off + 4 * i + 2) 2) ->
  u16s (avct fc dl n) = sub junk (Z.to_nat off) (Z.to_nat (4 * n)).
Proof.
  intros fc dl off n H0 Hn H Hfc Hdl. unfold avct, zseq.
  change (map (ctw fc dl) (map Z.of_nat (seq 0 (Z.to_nat (2 * n)))))
    with (map (fun k => wz ((fun k => if Z.even k then arr_get fc (k / 2) else arr_get dl (k / 2)) k)) (map Z.of_nat (seq 0 (Z.to_nat (2 * n))))).
  rewrite (u16_map_seq _ off (Z.to_nat (2 * n)) 0); [f_equal; lia| exact H0| lia|].
  intros k Hk. cbv beta. destruct (even_div2_cases k ltac:(lia)) as [[E D]|[E D]]; rewrite E.
  - rewrite Hfc by lia. f_equal. lia.
  - rewrite Hdl by lia. f_equal. lia.
Qed.

Lemma u32_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + 4 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> Z_to_le_bytes 4 (f i) = Z_to_le_bytes 4 (ole g (off + 4 * i) 4)) ->
  u32s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 4 * s) (4 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u32s]. rewrite le4_Z, Hf by lia. rewrite le_ole by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 4 * Z.of_nat s)) with (Z.to_nat off + 4 * s)%nat by lia.
  replace (Z.to_nat off + 4 * S s)%nat with (Z.to_nat off + 4 * s + 4)%nat by lia.
  rewrite sub_app. f_equal. lia.
Qed.

Lemma av32_orc_s : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + 4 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = swrap32 (ole g (off + 4 * i) 4)) ->
  u32s (av32 a n) = sub junk (Z.to_nat off) (Z.to_nat (4 * n)).
Proof.
  intros a off n H0 Hn H Hf. unfold av32, zseq.
  rewrite (u32_map_seq (arr_get a) off (Z.to_nat n) 0); [f_equal; lia| exact H0| lia|].
  intros i Hi. rewrite Hf by lia. apply swrap32_le.
Qed.
End Cells.

Lemma arr_u8_of_get : forall junk off n i, arr_get (arr_u8_of (orc junk) off 1 n) i = orc junk (off + i).
Proof. intros. unfold arr_u8_of. rewrite arr_get_init. unfold init_u8. rewrite wrap8_g by apply orc_range. f_equal. lia. Qed.
Lemma arr_u16_of_get : forall junk off stride n i, arr_get (arr_u16_of (orc junk) off stride n) i = ole (orc junk) (off + stride * i) 2.
Proof. intros. unfold arr_u16_of. rewrite arr_get_init, (init_u16_ole _ (orc_range junk)). f_equal. lia. Qed.
Lemma arr_s32_of_get : forall junk off stride n i, arr_get (arr_s32_of (orc junk) off stride n) i = swrap32 (ole (orc junk) (off + stride * i) 4).
Proof. intros. unfold arr_s32_of. rewrite arr_get_init, (init_u32_ole _ (orc_range junk)). f_equal. f_equal. lia. Qed.

Lemma cb_sub : forall m A (junk : list byte) (off n : nat), rw_cells psegs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells psegs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB psegs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as S.
  cbn [app mk_CB_cells] in S.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in S.
  apply rw_cells_app in S. destruct S as [_ S]. apply rw_cells_app in S. destruct S as [S _].
  cbn [cells_size csize] in S. rewrite Nat.add_0_r in S. exact S.
Qed.

Lemma cb_subZ : forall m A (junk : list byte) (off n : Z), rw_cells psegs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells psegs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub; [exact H| lia].
Qed.

Lemma ole_zero : forall g n b, (forall k, b <= k < b + Z.of_nat n -> g k = 0) -> ole g b n = 0.
Proof.
  intros g n. induction n as [|n IH]; intros b H; cbn [ole]; [reflexivity|].
  rewrite H by lia. rewrite IH by (intros k Hk; apply H; lia). lia.
Qed.

Lemma jw_zero : forall junk off, 0 <= off -> (forall k, off <= Z.of_nat k < off + 8 -> nth k junk b0 = b0) -> jw junk off = wz 0.
Proof.
  intros junk off H0 HZ. unfold jw. f_equal.
  rewrite (init_u64_ole (orc junk) (orc_range junk)). rewrite Z.add_0_r.
  apply ole_zero. intros k Hk. unfold orc. rewrite HZ by lia. reflexivity.
Qed.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition dsA_raw (pS pPB pPO pGZ pW pP pH : word) (s : deflate_state) (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 pS;
   C4 (wz (ds_status s)); CB 4 h1;
   C8 pPB;
   C8 (wz (ds_pending_buf_size s));
   C8 pPO;
   C8 (wz (ds_pending s));
   C4 (wz (ds_wrap s)); CB 4 h2;
   C8 pGZ;
   C8 (wz (ds_gzindex s));
   C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;
   C4 (wz (ds_last_flush s));
   C4 (wz (ds_w_size s));
   C4 (wz (ds_w_bits s));
   C4 (wz (ds_w_mask s)); CB 4 h4;
   C8 pW;
   C8 (wz (ds_window_size s));
   C8 pP;
   C8 pH;
   C4 (wz (ds_ins_h s));
   C4 (wz (ds_hash_size s));
   C4 (wz (ds_hash_bits s));
   C4 (wz (ds_hash_mask s));
   C4 (wz (ds_hash_shift s)); CB 4 h5;
   C8 (wz (ds_block_start s));
   C4 (wz (ds_match_length s));
   C4 (wz (ds_prev_match s));
   C4 (wz (ds_match_available s));
   C4 (wz (ds_strstart s));
   C4 (wz (ds_match_start s));
   C4 (wz (ds_lookahead s));
   C4 (wz (ds_prev_length s));
   C4 (wz (ds_max_chain_length s));
   C4 (wz (ds_max_lazy_match s));
   C4 (wz (ds_level s));
   C4 (wz (ds_strategy s));
   C4 (wz (ds_good_match s));
   C4 (wz (ds_nice_match s))].

(* 1.4: the tail takes bi_used (junk h3) and slid (junk h4), each followed by a zero pad; high_water at 5952. *)
Definition dsD_raw (pSB : word) (s : deflate_state) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0;
   C8 pSB;
   C4 (wz (ds_lit_bufsize s));
   C4 (wz (ds_sym_next s));
   C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz (ds_opt_len s));
   C8 (wz (ds_static_len s));
   C4 (wz (ds_matches s));
   C4 (wz (ds_insert s));
   C2 (wz (ds_bi_buf s)); CB 2 h2;
   C4 (wz (ds_bi_valid s));
   CB 4 h3; C4 (wz 0);
   C8 (wz (ds_high_water s));
   CB 4 h4; C4 (wz 0)].

Section Recast.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Variable b : blk.
Variable cs : cstrm.
Hypothesis H : rw_cells psegs m As [CB (Z.to_nat 5968) junk].
Local Notation g := (orc junk).
Local Notation s0 := (ds_of_oracle (orc junk) b cs).

Lemma recast_len : length junk = Z.to_nat 5968.
Proof. exact (proj1 (proj1 (proj1 H))). Qed.

Lemma recast_lenZ : Z.of_nat (length junk) = 5968.
Proof. rewrite recast_len. lia. Qed.

Local Ltac prep GA off n :=
  pose proof recast_len as LEN; pose proof recast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Lemma recast_A :
  rw_cells psegs m As (dsA_raw (jw junk 0) (jw junk 16) (jw junk 32) (jw junk 56) (jw junk 96) (jw junk 112) (jw junk 120) s0
                         (jp junk 12 4) (jp junk 52 4) (jp junk 73 3) (jp junk 92 4) (jp junk 148 4)).
Proof.
  prep GA 0 212. rewrite Z.add_0_r in GA.
  eapply rw_cells_recast; [exact GA| |].
  - unfold dsA_raw, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsA_raw, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match].
    rewrite ?le1_orc by lia.
    rewrite ?le8_orc_s, ?le8_orc, ?le4_orc_s, ?le4_orc by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 0) (Z.to_nat 212))).
    change (sub junk (Z.to_nat 0) (Z.to_nat 212)) with (sub junk (Z.to_nat 0) (sum_nat [8;4;4;8;8;8;8;4;4;8;8;1;3;4;4;4;4;4;8;8;8;8;4;4;4;4;4;4;8;4;4;4;4;4;4;4;4;4;4;4;4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_Bi :
  rw_cells psegs m (As + 2904) (dsBi_cells s0 (jw junk 2904) (jw junk 2920) (jw junk 2928) (jw junk 2944) (jw junk 2952) (jw junk 2968)
                                  (jp junk 2916 4) (jp junk 2940 4) (jp junk 2964 4)).
Proof.
  prep GA 2904 72.
  eapply rw_cells_recast; [exact GA| |].
  - unfold dsBi_cells, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsBi_cells, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_l_max_code ds_d_max_code ds_bl_max_code].
    rewrite ?le8_orc, ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 2904) (Z.to_nat 72))).
    change (sub junk (Z.to_nat 2904) (Z.to_nat 72)) with (sub junk (Z.to_nat 2904) (sum_nat [8;4;4;8;8;4;4;8;8;4;4;8]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_C : rw_cells psegs m (As + 5300) (dsC_cells s0).
Proof.
  prep GA 5300 8.
  eapply rw_cells_recast; [exact GA| |].
  - unfold dsC_cells. cbn [cells_wf cell_wf]. auto.
  - unfold dsC_cells.
    cbn [cells_bytes cbytes ds_of_oracle ds_heap_len ds_heap_max].
    rewrite ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 5300) (Z.to_nat 8))).
    change (sub junk (Z.to_nat 5300) (Z.to_nat 8)) with (sub junk (Z.to_nat 5300) (sum_nat [4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

(* 1.4: deflateInit2_ zeroes the state past its first 8 bytes (memset(s + 8, 0, 5960)) before the recast, so every
   byte from 8 on is 0. The tail's two pads are zero cells, and high_water (5952) reads the same zeros the 1.3.1
   oracle reads at 5944. *)
Hypothesis HZ : forall k, 8 <= Z.of_nat k < 5968 -> nth k junk b0 = b0.

Lemma sub_zero : forall n off, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub junk off n = repeat b0 n.
Proof.
  induction n as [|n IH]; intros off H8 Hn; [reflexivity|].
  pose proof recast_lenZ as LEN.
  rewrite sub_S by lia. rewrite HZ by lia. cbn [repeat]. f_equal. apply IH; lia.
Qed.

Lemma sub_zeroZ : forall off n, 8 <= off -> off + Z.of_nat n <= 5968 -> sub junk (Z.to_nat off) n = repeat b0 n.
Proof. intros off n H8 Hn. apply sub_zero; lia. Qed.

Lemma recast_D :
  rw_cells psegs m (As + 5881)
    (dsD_raw (jw junk 5888) s0 (jp junk 5881 7) (jp junk 5908 4) (jp junk 5938 2) (jp junk 5944 4) (jp junk 5960 4)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_dinit_kit ()) [] "#%]tp%1p%2p%3p%4p%5p'2g00hag005oS10g002[S11g005OS12g000Pg0013S13g001QS14Q!s%$g0026S15O1O1S16O1S17O1S18O1S19p,4junkO2S1:g006IS1;g00jMS1<Q!si'!sl%e1S1=!s4$!s++=!s2'!t+&>O1S1?!s2%@!s,%AO1!s$,S1BO1S1CO3S1Dg00jkQ!uB$3:S1Eg004oS1FQ1:O1S1GQ1BO3p,1Hg00lXS!s-$n6S1Ip,1mp,2Asg00]7S1Jg00oRS1Kg010oS1LQ1C!uN+g00E^S1MQ1KO1O3O4g012LS1NQ11Q1C!s+$HQ!s{-Q1JQ1KQ1Lf0!sk+Q!sf-i201npB0120f0Q1:f2O6!si;Q1:!sj8g012j!sU+!sI&Q1<!vm'!v|/!w&+?!vh/!vp,O!s^'!sO+>!sE/Pf0g014LQ1DQ10Q1EQ1Gg00VeS1Qg0044S1RQ1BO2S1SO3S1Tg00WBS1U!v8$E!sZ$1O1Q1F!se%O1!s?$1g0153!sx'Ff!sI%f0O1O!s<%1f1f0O3g015P!s1$2O3i211y!vY$1i221x!s1$2Q1:!tb%OfS1V!tp%O2S1W!we$EQ1QQ1Rf0O2!sU%S1XQ1BO1g00Z2S1Y!sI$!ty%EQ1;Q1Ef0!t#'FQ1Xg00ZWS1ZQ1B!s%$!t0%!ug$[O<O<f3O4S1\Q!up$E9!z<&]g003XS1^Q1R!t^&_g00[DS1`Q!vP+ag00[fS1bg00\@S1cg00\[S1d!sI,e!vB'S!{6$O2Q1cQ1^!tY$RO2S1f!sG-RO3O2O2S1g!s5$EQ1Mg00F>S1h!ug$00S1iQ!s3&a]S1j!wX$g00GHS1k!s3'JTS1lg00HJS1m!s;'I5S1ng00ITS1oQ1og00J4S1pg00K8S1qQ!}8$KcS1r!tH$!tk$sg00LFS1tQ!s<&OO2S1uO4g00MPS1vO7g00NRQ!t6&Q1pO2S1wg00O4f0f2Q1Vg00P@S1xg00P`S1yO2!uh$xg00Q@f0f2O2Q1yO3dg00Ql!tJ%f!|5$S1zi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q!ww&OO2f0i267__arith!sD$6S1{i272z0!s5$7i282H!s2%8i294cstr!s4$9i2:4LEN!sB%:Q!y4$Q1]Q1_Q1aQ!wd-!wR$Q!wZ&Q!wU&Q!wP&Q1l!v6,nQ!w<$Q1pQ!w2$Q1sQ!vu,PO2S1|O4Q1vO7Q1wQ1z!uh%!u\%!uS1PO2f!ti%6!u?%!u9%!u1%!u%Ap-0p-0!|;'JQ1hg00]WS1}g00^CS1~!xu$163S20!s1&\!s-%7=!#85$2S21g00^lS22!yJ%_US23Q23g00`4S24O1O1S25O2S26O3Q!sz$Q!su$Q21Q!s\$Q23Q!sO$2O3!s8'4O2O3S27O!so$SS28!#63%h!#3[$!{_,?!tF%FjS29Q1Ef2O2f!wD+O4S2:Q!{s,GfS2;!wN7g00b;S2<!sB;_S2=!sB:cCS2>!sB7f4O6S2?!xh@g00LmS2@!wI$4!vs+Ag00cgS2B!y&'BO2S2C!y&&S2DO7Q!t_9!y~A2C!y~$s!ys'!u/:5O6S2EO7!~/%0S2FQ1oO1Q!vZ9!tAB!uR%!xp$GQ2BQ2A!tL+!s}&!v?BdNS2H!sk$uQ1|O3Q1tQ2G!sk&O8O8!|2;i2;4__x1pB012;i2<4__x!#90$<i2=4__p!sB%=i2>4__p!sB%>!|#1bQ1cf!#4U$Ef1!#7_-ff3O2O!sA+f2O3Q1^g004RS2IQ1O!}U%2O2pB1000!s++12;!s+$<!s+$=!s+$>f0!t2,RO3S2JQ1ef1Q1Gf2f4O6!~CAO9!#?^+Q2I!#?a%OO2S2K!#?i,;Q1PO1S2Lg00C=S2M!#?V';Q1OO1S2NQ2LO3S2O!#@4-S2PO4g017[!t-%KQ2Pg019@g01:b!#@B-4!s%7@O1S2QO1S2RO1S2S!#?z,2TO2S2Ug01<?g00:nS2V!#A]&1p,1bp,2csO3S2Wg01=gS2X!t=+OQ23!s%1!#EQ$2Y!t''ZO3Q!sW-<!#B/,!s+$!t^%[O1S2\!ta,]Q2Y!s_7!#Bn0!uG%^O1S2_O1S2`O1S2a!sj'bQ25!tK:!tH%!sZ$c!tC,d!tC:!u#/AO1S2eO1S2f!s_,g!s_$O7S2hf0g01?DS2i!#BU$Q12Q19Q!xT,2NQ2ZO3S2jO2!s0$Q1cg01?_S2kQ1cQ!s+5!sn91;Q2]O1S2l!tK$S2mO2!s0&n!sn9!szIbO1S2o!vY$S2pO2!s0&q!sbGdO1S2r!tT&s!t^+t!tLMgO1S2u!s^&v!sh+w!sb&2kO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2g00SdS39!wg0g00UIS3:g00V4S3;g00VNS3<!x,&2S3=Q1:O2Q1^Q2I!#G:$!~J%3>!#Iw,5!y8&3?O2S3@Q1GO2Q!#IB'3;Q1F!#4]$WgS3AQ3=Q3@g00XIS3B!#IN$!#Gr,Eg00XoS3C!s\$!s%$2Ig00YOS3DQ2NQ3>Q!#HNDQ1ZQ1O!s%$!#HI$OO2O<Q2ZQ3?!s9&3?O2OB!#I~$Q1WO<!#@G&`!u\'!#79$Q!#H#%!um$!#Ka$E!tS$O!#H#-O!#F:$3F!sG-!#H#%!s2$!#A;5Q1}!#@5&6Q27O3Q!#?c0S3G!#Ck'!#?C+!#;b:!#?98!#=S:!#>lAQ!#<0$1u!#;C&!#>DX1u!#>D1E!sq%!#=|@2D!#=GGQ!#=B$2G!#@I%!x>$!#=J$A!#=JE!#=B$!#=:$!#=2$!#=&C0!xb-3F!#=&/2Q1BO3S3H!|9%f2!t]$f3!#=$K2JQ3EQ1Gf1f2f7!#<s<O4O4Q2iQ2kQ38g01@;S3I!s7'7Q!s2,6!s2-5!s2'nQ34Q!~c-lQ2YQ3:Q3;Q3<!s5%O2S3J!~T52]O2S3K!~T$6O1S3LO2S3M!~J:Q3AQ3JQ3MQ!~@7Q!~;1Q3DQ2lQ3K!~6J2]Q2]!}{&2]!~6%YQ3L!~6'!th$N!~9=2]!~92!uR%O!}p'KQ2]!~9-2]!~9&P!sG,!~9,K!~93!}k~!}kJr!v7'S3Q!}va3Q!}v~!}v4!w~$R!}y4S3S!}|r!xM,3P!}|&!}o/L!}o/S3T!}rHO!}rR3!}U-2!s2-1!s2-0!s2,2~!s2'qQ2}!}y/oQ25!}y-oQ25O2S3U!}y6bO2S3V!#Cv&!#FA$3WO2S3X!}~?UQ3X!}~LoQ3V!}~KbQ2b!}~'b!}~%5Q3W!}~'W!#=6>2b!}{3!uT$Y!}Z'VQ2b!}{/b!}{&Z!sG,!}{,V!}{~!}{`!uJ$[!}{b[!}{~!}{4!ye$\!#<v~!}x$!xJ+3Z!}x6W!#<iSY!}uQ2|!}E'tQ2{!}E/r!#<@0r!#<@%]!}E6dO2S3^!#5N%_!}8?]Q3_!}8LrQ3^!}8KdQ2d!}8'!t]$`!#<;'!#<0?d!}33!sc$a!|j'^Q2d!}3/d!}3&b!sG,!}3,^!}3~!}3`!uJ$c!}3bc!}3@!#:yt!w>+3b!|#'!#:_Ha!{hRz!#:;,y!s2'wQ2x!{t/u!{t1u!{t&d!{t6gO2S3e!{t&f!{t?dQ3f!{tLuQ3e!{tKgQ2g!{t'g!#E-,!{q@g!{q3!u?$g!{P'eQ2g!{q/g!{q&h!sG,!{q,e!{q~!{q`!uJ$i!{qbi!{q~!{q7!w>+3h!{qQg!{qRkQ3IQ3IO4!s$Eg01@WS3j!#dX+2ZQ2jO2S3k!s:%g01B6S3lQ2UO1!s9+CSS3mg01E0S3nQ13!#`@,7!#`0'3og01EVQ2WO1O2!sd'Q3mQ3nQ!sC$G@!sC>Hg!sC31LQ2YQ2mO2!sT'l!sT+JM!sq4!sC,L3!t6>M\!sC>OB!sC2g01Pg!sE+RD!tr75Q2p!tr,!ss,Si!uH:s!sT4!}M&pO1S3q!uG5UP!sp:v!sp,q!$&K,!s$@S3r!s/$1eQ3jQ2hO1eQ1N!~H$9O1S3s!#ae1TO1Q23Q2ZO1S3tO3S3uQ3sQ10Q3sg01W9S3vQ19Q2jQ!s/$f0!s-%g01WVS3w!u<+XnS3xQ!#in,!#gS3SO1S3y!yh,z!#4L&1S3{!s|%Q!sw'Q!sr<=Q!sj/|!sj-}!sjL4Q!#jH,3~!sj,4!uT&Q2m!u]+ZLS41!u]+[dS42!u]@[!t$'O1S43!t&-4!t&&!st'Q!so?!tt%^O1S45!sw/6!sw-7!ugN1=Q45O1S48!sr,9!sr-:!wGN!sj/;!sj-<!vR+]B!vO+^Z!sn9!#m|'4=!si->!wF'p!t^2g01`8!tc?2`!tc,?!sx%!|a$S4@!sz's!sz-pO1S4A!wXB!#E3$!ti&B!sm'v!s\'A!}K$9O1S4C!}2$4D!}E44EO3S4F!s<1!sp'OQ4CO3S4GO3i2?1lpB012?Q1NQ!}^343O1Q!}V$4H!}V+!sm'!}Q&Q3u!s/'!|]+!{z'!{?4f0Q!td44GO3!tQ>6!tQ+I!tQhQ4H!tZ,E!tZ1!t\A2r!tW&J!tWqQ4I!s/'!{v'!{;'Q!zY5!yo5!yg'f0Q!xy5!uWO1;Q4?O1!#qr$4K!u\~!u\C!#8>&!u[5Q4J!u\$S4LO3S4MO3S4N!ue\3z!ue+O!ueD!tc+!xBuKQ4NO3S4PO3S4QO3S4RO3S4S!u='S4TO3S4U!uMK|!uM+V!x4E4O!uV+!t0M~!t0+W!t0MQ4V!t9,T!wlL49!t;+X!t;VQ4W!sS'!wm<f0Q!w4,!tgM;!tg+Y!tgzQ4X!tp,R!tp5!trE=O1!#~J$4Z!tr~!tr$Q4Y!t{,Q!t{7!t}6g01aUS4[!tV$nQ18!#F7$4\!vx&]!u+,4Af0!sc'S4^Q1!{D$4]O2S4_!um1!#=;/!$+Z+4`!wx+ag01b4S4bQ4`Q2Y!#Rb&!$?2_!$9$$<Q17O1S4cO2S4d!$?E+4`O2S4e!#P=&!$?E=4c!sS$!$?E/9Q3:!#V_%4`Q1FQ2YO1S4fO2S4gQ1B!#V}'4`!#Vr$4h!$:[$4iQ1U!#Pa&^!#V#/^!s=%g01c_Q1^!$J?%!$7@$!s+%2S4jQ4gQ4hQ3B!sk'!s%-2I!sw0!s18!sJ$!s%$V!t;%d=!tF+d`Q2I!tF&4O2i2@1m!s]$@!s+$0S4kQ4`!uh$V!vb'Q4fQ3LQ1Y!#Xy/!#Xv%!t[91!$%l&!$M2$!$L2&4l!#X_+<S4mOB!$Ke&[!#Xd+!y$_!#gs$4eQ!#re'C!xmC4i!xe1O4O4O6!{h+Q4aO3S4n!~J&4]Q4^Q!{d@!$4_+4o!{d+pQ4bQ4o!{_j!{L0oO2S4q!{LJo!{L>oQ!{D%r!{D0o!{D&s!{D&t!{D>4jQ4rQ4s!zz`4k!tY$o!z@'o!z@+!yG}q!yGOt!yGBpO3!yD'[Q19Q4\!#FG%!#S{+f0!yW;!#MM$eO!#Ot,v!#Ha'w!#9p1!sx-Q4u!#7S+!#7P&uO2Q4w!z9$vQ3t!z9tvO2S4x!z9Jv!z9>vQ1FQ3tO1S4yO2S4z!zA0vQ!#8&${!zA&|!zABzQ4{!zAdv!td$V!u^'Q4yQ4c!#5[N4lQ3t!sZ$!sk%cO2O<S4}!{&{xQ4d!{&L|!{&84JQ4bQ2d!yBp!#oh'!y7B2d!y7=2dQ!y/%~!y//2d!y/%50!y/%51!y/B~Q50!y/c!#uI$3`!y#&!x>|3c!x>$S52!xAI51!#4E>JQ4wO3Q4ng006i!#3<'O1S53g007c!s3$!#E~~!s/%ZQ4QO3S54O3S55O3S56O3S57O3S58O3S59O3S5:O3S5;O3S5<O3S5=!#YC+!th~!s\'!#P4,!s8&!#Rs'aQ4LO3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3S5KO3g00<LS5LQ3s!s%%!$2M%5MQ!wY$=GS5N!sC&53Q53O4S5!uc&O1S5Pg00=nS5Q!sG$M!sd'RQ!s\%!sm$Q5OO4S5Sg00>[Q5RQ!s1$?QS5T!sJ'OQ!s2%!t4$g00@H!xx$!yT$3S5UQ5PO4S5VQ2jg00A7S5WQ3sQ2jO2Q5=Q5KQ!u9%!t>'Q5PQ5VQ3uQ!sO%3uO2Q5<Q5J!sO94O!sO&4OO2Q5;Q5I!sO:V!sO'VO2Q5:Q5H!sO:W!sO'WO2Q59Q5G!sO92m!sO&2mO2Q58Q5F!sx:H!sx'HO2Q57Q5E!sO:I!sO'IO2Q56Q5D!sO:X!sO'XO2Q55Q5C!sO:Y!sO'YO2Q54Q5B!sO:Z!sO'ZO2Q4QQ5A!ul:p!ul'pO2Q4PQ5@!sx:K!sx'KO2Q4NQ5?!sx:s!sx'sO2Q4MQ5>Q5Q!z,%Q!yX$!#Gn$f0Q4LQ4L!s}'LO2O:O;!s$=Q4GQ4G!sU'GO2O9i2A5lemmapB012Af2!#A@&pQ!#Ss~!#Ss-!#31J!s/&J!sA'!#gx%f0Q!#go$!s$C!#Vg44w!u[~!u[^!#au+!#jT'p!u[&S5X!u^U2O!x;~!x;`wQ!uFE!#Y&,5Yg00RK!#Yl$eD!#Ig'OQ1JQ11Q2Z!s/&3t!s8'Y!s/E!sS+!s\?5!s/4!swF!sA0MQ11!#z%DO!xS$ZO3S5[Q5Y!#K@%5[O2!#l9-Ng01fjQ5ZO1O3g01hF!sA'5!$Xu$!#Al${!#@I'6Q4Gg01io!wO$OO2O6Q4Jf0O6Q4Af1O6O2i2B2ZH!sX$Bi2C2ZB!s2$Ci2D2ZA!s2$DQ4>g01j!tW+4=!#\fg!$tr,4=O2S5\!#FaE1R!sS$!#Fa1!t]&!$Z0,27!$Y}25]!$1;+9Q1Ef1O2S5^!$1EB!$0lE!$pw+5_!$BMN5\Q!$BB'!$n^+!$0L@!u[$!$0%%1BO3S5`!#OG&=!$Ah$1!$Ah,12;f0Q1Gf5O2S5a!#FX16Q4<g01koS5!$kZ'4;!xJt;O2S5c!xJJ;!xJ=!x/-!w}E!wPRc!#Wa+!wPO!wC,;!$Q#$!wC2Q!w:7:Q!w5-9!w5t9O2S5d!w5J9!w5~!w5>d!w5c9!w5M0!w5-3~!w5s3~O2S5e!w5I3~!w5~!w5>e!w5b3~!w5L3}!w5/|!w5t|O2S5f!w5J|!w5~!w5>f!w5c|!w5M{!w5/z!w5tzO2S5g!w5Jz!w5~!w5>g!w5cz!#3SL@g01mQ!#7d'?!#7ds?O2S5h!#7dI?!w7~!w7>h!#7db?!w7MBg01o5S5i!#G+'d!w:m3!#?|I!#e'5!w/~1EQ!#c5%!v|U50!vtH7Q!vo,46!{'t6O2S5j!{'J6!{'~!{'>j!#lW+!{'Y6Q4c!{'J4!w5/3!w5t3O2S5k!w5J3!w5~!w5>k!w5c3!w5M!$E9:T!$E9%S5lO1!wY-2T!wYs2TO2S5m!#3dIT!wY~!wY>m!wYb2T!wYL10Q3sg020WS5nQ1!$So$!$Xx%Q3lQ!wW$!$SU&Q5nQ2PO1S5oO3e!#]X%5nQ2!u|$oO3eO7i2E2G!#WE$Ei2F2H'!s2$F!s+%i2G4LENZ!s4$Gi2H3LEN!s3$Ho").
Qed.

Local Ltac arr_prep GA off n :=
  prep GA off n; apply u8arr_of_rw_cells in GA.

Lemma recast_lt : dlt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 212 2292.
  unfold dlt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_ltree_fc ds_dyn_ltree_dl].
  rewrite (avct_orc junk _ _ 212 573) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_dt : ddt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 2504 244.
  unfold ddt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_dtree_fc ds_dyn_dtree_dl].
  rewrite (avct_orc junk _ _ 2504 61) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_bt : dbt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 2748 156.
  unfold dbt, u16arr. cbn [dl_As ds_of_oracle ds_bl_tree_fc ds_bl_tree_dl].
  rewrite (avct_orc junk _ _ 2748 39) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_blc : dblc m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 2976 32.
  unfold dblc, u16arr. cbn [dl_As ds_of_oracle ds_bl_count].
  rewrite (av16_orc junk _ 2976 16) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_heap : dheap m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  prep GA 3008 2292. apply u8arr_of_rw_cells in GA.
  unfold dheap, u32arr. cbn [dl_As ds_of_oracle ds_heap].
  destruct GA as [GB GW]. split.
  - rewrite (av32_orc_s junk _ 3008 573) by (try lia; intros i Hi; rewrite arr_s32_of_get; f_equal; f_equal; lia). exact GB.
  - rewrite av32_length. rewrite sub_length in GW by lia. exact GW.
Qed.
Lemma recast_dep : ddep m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 5308 573.
  unfold ddep. cbn [dl_As ds_of_oracle ds_depth].
  rewrite (av8_orc junk _ 5308 573) by (try lia; intros i Hi; rewrite arr_u8_of_get; reflexivity). exact GA.
Qed.
End Recast.

Lemma recast_bytes : forall m A (junk : list byte) n, rw_cells psegs m A [CB (Z.to_nat n) junk] -> 0 <= n ->
  u8arr psegs m A (av8 (blk_bytes (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat n) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  rewrite (av8_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_bytes; rewrite arr_get_init; unfold init_u8; rewrite wrap8_g by apply orc_range; reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.

Lemma recast_ush : forall m A (junk : list byte) n, rw_cells psegs m A [CB (Z.to_nat (2 * n)) junk] -> 0 <= n ->
  u16arr psegs m A (av16 (blk_ush (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat (2 * n)) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  unfold u16arr.
  rewrite (av16_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_ush; rewrite arr_get_init, (init_u16_ole _ (orc_range junk)); reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation wq := (Z_to_bv 64).

Lemma relro_clean_of_zl : forall m, zl_statics m -> relro_clean m.
Proof.
  intros m (N1 & N2 & _) a Ha. unfold RELRO_LO, RELRO_HI in Ha. unfold ZL_RELRO_LO, ZL_RELRO_HI in N1. unfold ZL_GOT_LO, ZL_GOT_HI in N2.
  destruct (Z_lt_le_dec (bv_unsigned a) 0x2d6d0); [apply N1| apply N2]; lia.
Qed.

(* 1.4: zcalloc / zcfree are file-static and deflateInit2_ takes their addresses pc-relative (auipc + add); only
   the error path's z_errmsg slot (gzio 1.4: 0x2d630) is still read from the GOT. *)
Lemma got_zalloc_relro : forall m, relro_clean m ->
  rw_cells psegs m 0x2d728 [C8 (wq 0x2d610)].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  pose (cs := [C8 (wq 0x2d610)]).
  apply (InitMem.rw_cells_recast psegs m 0x2d728 [CB 8 (cells_bytes cs)] cs).
  - apply (InitMem.rw_cells_image0 psegs m 0x2d728 (cells_bytes cs)).
    + intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
    + vm_compute. reflexivity.
    + lia.
    + change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
  - cbn. repeat split; exact I.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.

Lemma cells_merge44 : forall m A pre (a b : word) post, rw_cells psegs m A (pre ++ C4 a :: C4 b :: post) ->
  rw_cells psegs m A (pre ++ CB 8 (le4 a ++ le4 b) :: post).
Proof.
  intros m A pre a b post H. eapply Zh_kit.rw_cells_recast; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in *. split; [rewrite length_app, !length_le4; reflexivity| tauto].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma cells_split8_0 : forall m A pre post, rw_cells psegs m A (pre ++ C8 (wq 0) :: post) ->
  rw_cells psegs m A (pre ++ C4 (wq 0) :: C4 (wq 0) :: post).
Proof.
  intros m A pre post H. eapply Zh_kit.rw_cells_recast; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in *. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. change (le8 (wq 0)) with (le4 (wq 0) ++ le4 (wq 0)). rewrite <- !app_assoc. reflexivity.
Qed.

Lemma u16s_zero_seq : forall (f : Z -> Z) n s, (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = 0) ->
  u16s (map (fun i => wq (f i)) (map Z.of_nat (seq s n))) = repeat b0 (2 * n).
Proof.
  intros f n. induction n as [|n IH]; intros s Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite (IH (S s)) by (intros i Hi; apply Hf; lia).
  replace (2 * S n)%nat with (2 + 2 * n)%nat by lia. rewrite repeat_app. reflexivity.
Qed.

Lemma av16_zero : forall (a : arr) n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) ->
  u16s (av16 a n) = repeat b0 (Z.to_nat (2 * n)).
Proof.
  intros a n Hn Hf. unfold av16, zseq. rewrite (u16s_zero_seq (arr_get a) (Z.to_nat n) 0) by (intros i Hi; apply Hf; lia).
  f_equal. lia.
Qed.

Lemma c2_u8arr : forall m A (w : word), rw_cells psegs m A [C2 w] -> u8arr psegs m A (le2 w).
Proof.
  intros m A w [[_ Hb] Hw]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. cbn [cells_size csize] in Hw.
  split; [exact Hb| rewrite length_le2; exact Hw].
Qed.

Lemma head_cleared : forall m A (a : arr),
  rw_cells psegs m A [CB (Z.to_nat 65534) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))] ->
  rw_cells psegs m (A + 65534) [C2 (wq 0)] -> arr_len a = 32768 ->
  u16arr psegs m A (av16 (arr_fill (arr_set a (32768 - 1) DeflateState.NIL) 0 (32768 - 1) 0) 32768).
Proof.
  intros m A a H1 H2 LEN. apply u8arr_of_rw_cells in H1. apply c2_u8arr in H2.
  unfold u16arr. rewrite (av16_zero _ 32768) by (first [lia | intros i Hi; apply RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat b0 (Z.to_nat (2 * 32768))) with (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534) ++ le2 (wq 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length. replace (A + Z.of_nat (Z.to_nat 65534)) with (A + 65534) by lia. exact H2.
  - change (le2 (wq 0)) with (repeat b0 2). change (Z_to_bv 8 (0 mod 256)) with b0. rewrite <- repeat_app.
    replace (Z.to_nat (2 * 32768)) with (Z.to_nat 65534 + 2)%nat by lia. reflexivity.
Qed.

Lemma dhead_LM_cleared : forall m L X, ds_hash_size X = 32768 -> dlens X ->
  rw_cells psegs m (dl_Ah L) [CB (Z.to_nat 65534) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))] ->
  rw_cells psegs m (dl_Ah L + 65534) [C2 (wq 0)] -> dhead m L (RefDeflateInitLib.LM X).
Proof.
  intros m L X EHX LENS POST H2.
  unfold dhead, RefDeflateInitLib.LM, DeflateLz.clear_hash. FillWinModel.dsred. rewrite EHX.
  apply head_cleared; [exact POST| exact H2| exact (ln_head _ LENS)].
Qed.

Lemma errmsg6_relro : forall m, relro_clean m -> rw_cells psegs m 0x2d640 [C8 (wq 0x1055e)].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  pose (cs := [C8 (wq 0x1055e)]).
  apply (InitMem.rw_cells_recast psegs m 0x2d640 [CB 8 (cells_bytes cs)] cs).
  - apply (InitMem.rw_cells_image0 psegs m 0x2d640 (cells_bytes cs)).
    + intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
    + vm_compute. reflexivity.
    + lia.
    + change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
  - cbn. repeat split; exact I.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.

Lemma zs_tail_recast : forall m A pre (jrest : list byte), rw_cells psegs m A (pre ++ [CB 24 jrest]) ->
  exists (dt : word) (p3 : list byte) (adl resv : word), rw_cells psegs m A (pre ++ [C4 dt; CB 4 p3; C8 adl; C8 resv]).
Proof.
  intros m A pre jrest H.
  assert (LEN : length jrest = 24%nat).
  { destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [_ [W _]]. exact W. }
  destruct (Zh_kit.le4_of_bytes (firstn 4 jrest)) as (zd & _ & Ed); [rewrite length_firstn; lia|].
  destruct (Zh_kit.le8_of_bytes (firstn 8 (skipn 8 jrest))) as (za & _ & Ea); [rewrite length_firstn, length_skipn; lia|].
  destruct (Zh_kit.le8_of_bytes (skipn 16 jrest)) as (zr & _ & Er); [rewrite length_skipn; lia|].
  exists (wq zd), (firstn 4 (skipn 4 jrest)), (wq za), (wq zr).
  eapply Zh_kit.rw_cells_recast; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 _]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf]. repeat split. rewrite length_firstn, length_skipn. lia.
  - rewrite !cells_bytes_app. f_equal. cbn [cells_bytes cbytes]. rewrite Ed, Ea, Er, !app_nil_r.
    transitivity (firstn 4 jrest ++ skipn 4 jrest); [f_equal| apply firstn_skipn].
    transitivity (firstn 4 (skipn 4 jrest) ++ skipn 4 (skipn 4 jrest)); [f_equal| apply firstn_skipn].
    rewrite skipn_skipn. change (4 + 4)%nat with 8%nat.
    transitivity (firstn 8 (skipn 8 jrest) ++ skipn 8 (skipn 8 jrest)); [f_equal; rewrite skipn_skipn; reflexivity| apply firstn_skipn].
Qed.

Lemma agree_on_trans : forall lo hi m1 m2 m3, agree_on lo hi m1 m2 -> agree_on lo hi m2 m3 -> agree_on lo hi m1 m3.
Proof.
  intros lo hi m1 m2 m3 H1 H2 a Ha. destruct (H1 a Ha) as [E1 W1]. destruct (H2 a Ha) as [E2 W2]. split; [congruence| auto].
Qed.
Lemma agree_on_refl : forall lo hi m, agree_on lo hi m m.
Proof. intros lo hi m a _. auto. Qed.

Inductive Box (P : Prop) : Prop := box : P -> Box P.
Lemma unbox : forall P : Prop, Box P -> P.
Proof. intros P [H]. exact H. Qed.
