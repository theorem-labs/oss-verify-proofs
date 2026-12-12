(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/E1/MemRel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MemRel () := KReplay.lz_vm "##k=I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf23nat!sE>4list00C;9OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2E16MemRel3FXG8WithSegs5cellsC56Stdlib6ZArith6BinInt1Z2le!sB<6of_nat!wC>Z01!sd<3add!sC=mul!sC=pow!tC@2C!wn<length!w/25Logic2or!wI4!s@%3and00!vB>t!sB34Znat5Nat2Z9is_nonneg!sg<>pow_po!sN'!tR84True!tS>:pow!sf&K!y]A2I4!sj&9micromega:ZM!s1';!t#%!yu$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK2K!|g@!sEB1!t5K7!v+N1!wLB!tC76VarMap1t03!sD@2!sD@1I!sD?!x@75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#5%<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!x{F3Op203K!uOA!xm=!#8y&2!uQF!t~F7!sIE2!uII5!#;IF!t`F3!sIE5!yL<8B!ur&!sH6!|y-CZ!sT$Checker_soundK!#7{7eq01!zC=bool!#>}-!sF81I!t$;0!ttA=!tt0!sR6!}M&4find!wkD!#43%!v}?3Pol!x]8!sG0!shD1!#?Ov@cell_write_other!{fF6C8!tW^7CatExec6wbytesC9!uKa:SymEx2Expr2zw!#<w;8eqb_spec!z4<7reflect!#=d=3eqb!wKw4cellC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!vd%!{r78eq_ind_r!u&w?!yO-same!tP83not!|o+!vl&:!s,%_dec;Z_lt_le_d!w^46Specif7sum!~l8!#DK+!#:'F7!#6jH!#3Y85False!tP>2!{vhD!#G'$_!xF0!#5z<prod00!#Gy;8list_ind!xjw6fields!t%wFlayout!#4:$s_disjoint!t9w=!t9&within!vh23Nat3add!z|+5Lists4List9nth_error!#?5C!#EF=!x/$!#NG+5!{|$8PeanoNa!tN%le!#3uw!y2%upd!uj7sub!{O8!#LX$1!z/<9andb_prop!sI<3orb!uf@eqb!#6z<leb!t$<4and!sa=6leb_le!#>$5;ZifyClasses;rew_iff_rev!sQB5mkrel!#5H77iff_sym!#Q1=7inj_iff!t3B6mkapp2!vO@!#T[5!t73!{&/!uD<app!sn>8inj_succ!soB7!v`&!#AjJ4!#V,?3!up?6eq_dec!wI86!#;=$!sB<sym!#E1A!#WP25!tI$!#VO-!ta7leb_g!#Vr>6inj_lt!|m83an!~lCsu!|L@8sub_diag!sK@leb_refl!x9+4Bool!s'$8or!}w&!w?Ab_eq!xxB9not_morph!#=3E3!u#D!#C>?8BoolSpec!#[m4!w}&!#Z?-!x#;!#_74!x#4!#_Y<3max!sC=!w~/!t&5;!|k%b_!sj?8max!u|$!vmF5!#OOD4C:!#9Lk7franges!syn9agree_out!s{n:in_!ty'!#<Bu>cell_!u/w<disj!u1'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section FXG. Context {fx : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Definition franges : Type := list (Z * Z).

Fixpoint in_franges (F : franges) (x : Z) : Prop :=
  match F with
  | [] => False
  | (lo, n) :: F' => (lo <= x < lo + n) \/ in_franges F' x
  end.

Definition disj_franges (F : franges) (a n : Z) : Prop :=
  forall x, a <= x < a + n -> ~ in_franges F x.

Definition sub_franges (F : franges) (a n : Z) : Prop :=
  forall x, a <= x < a + n -> in_franges F x.

Lemma disj_franges_nil : forall a n, disj_franges [] a n.
Proof. intros a n x _ H. exact H. Qed.

Lemma disj_franges_cons : forall lo len F a n,
  (a + n <= lo \/ lo + len <= a) -> disj_franges F a n -> disj_franges ((lo, len) :: F) a n.
Proof.
  intros lo len F a n Hd HF x Hx [H|H]; [lia|]. exact (HF x Hx H).
Qed.

Lemma sub_franges_here : forall lo len F a n,
  lo <= a -> a + n <= lo + len -> sub_franges ((lo, len) :: F) a n.
Proof. intros lo len F a n H1 H2 x Hx. left. lia. Qed.

Lemma sub_franges_later : forall r F a n,
  sub_franges F a n -> sub_franges (r :: F) a n.
Proof. intros [lo len] F a n H x Hx. right. exact (H x Hx). Qed.



Definition mapped (mem : word -> option byte) (a n : Z) : Prop :=
  forall x : word, a <= bv_unsigned x < a + n -> mem x <> None.

Lemma mapped_sub : forall mem a n a' n',
  mapped mem a n -> a <= a' -> a' + n' <= a + n -> mapped mem a' n'.
Proof. intros mem a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

Lemma mapped_wbytes : forall mem a n (b : word) bs,
  mapped mem a n -> mapped (wbytes mem b bs) a n.
Proof.
  intros mem a n b bs H x Hx. apply wbytes_grows. exact (H x Hx).
Qed.

Definition agree_out (F : franges) (mem mem' : word -> option byte) : Prop :=
  forall x : word, ~ in_franges F (bv_unsigned x) -> mem' x = mem x.

Lemma agree_out_refl : forall F mem, agree_out F mem mem.
Proof. intros F mem x _. reflexivity. Qed.

Lemma agree_out_trans : forall F m1 m2 m3,
  agree_out F m1 m2 -> agree_out F m2 m3 -> agree_out F m1 m3.
Proof. intros F m1 m2 m3 H12 H23 x Hx. rewrite (H23 x Hx). exact (H12 x Hx). Qed.

Lemma agree_out_weaken : forall F G m m',
  agree_out F m m' -> (forall x, in_franges F x -> in_franges G x) -> agree_out G m m'.
Proof. intros F G m m' H HFG x Hx. apply H. intro HF. exact (Hx (HFG _ HF)). Qed.

Lemma wbytes_inside : forall mem (b : Z) bs (x : word),
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  ~ (b <= bv_unsigned x < b + Z.of_nat (length bs)) ->
  wbytes mem (zw b) bs x = mem x.
Proof.
  intros mem b bs x Hb Hbn Hx.
  destruct (Z_lt_le_dec (bv_unsigned x) b).
  - destruct bs as [|c bs']; [reflexivity|].
    apply wbytes_below; rewrite u_zw_small; cbn [length] in *; lia.
  - apply wbytes_above. rewrite u_zw_small by (pose proof (u64_range x); lia). lia.
Qed.

Lemma agree_out_wbytes : forall F mem mem' (b : Z) bs,
  agree_out F mem mem' ->
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  sub_franges F b (Z.of_nat (length bs)) ->
  agree_out F mem (wbytes mem' (zw b) bs).
Proof.
  intros F mem mem' b bs Hag Hb Hbn Hsub x Hx.
  rewrite wbytes_inside by (try lia; intro Hin; exact (Hx (Hsub _ Hin))).
  exact (Hag x Hx).
Qed.

Section WithSegs.
Variable segs : list Segment.

Definition cell (mem : word -> option byte) (a : Z) (w : nat) (v : Z) : Prop :=
  rdn segs mem (zw a) w = Some (Z_to_le_bytes w v).

Definition cells (mem : word -> option byte) (P : Z) (stride : Z) (w : nat) (n : Z) (f : Z -> Z) : Prop :=
  forall i, 0 <= i < n -> cell mem (P + stride * i) w (f i).


Lemma rdn_agree_out : forall F mem mem' a n,
  agree_out F mem mem' -> disj_franges F a (Z.of_nat n) ->
  0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
  rdn segs mem' (zw a) n = rdn segs mem (zw a) n.
Proof.
  intros F mem mem' a n Hag Hd Ha Han.
  destruct n as [|n']; [reflexivity|].
  apply rdn_ext; rewrite u_zw_small by lia; [lia|].
  intros x Hx. apply Hag. apply Hd. lia.
Qed.

Lemma cell_agree_out : forall F mem mem' a w v,
  agree_out F mem mem' -> disj_franges F a (Z.of_nat w) ->
  0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell mem a w v -> cell mem' a w v.
Proof.
  intros F mem mem' a w v Hag Hd Ha Haw Hc. unfold cell.
  rewrite (rdn_agree_out F mem mem' a w Hag Hd Ha Haw). exact Hc.
Qed.

Lemma cells_agree_out : forall F mem mem' P st w n f,
  agree_out F mem mem' -> disj_franges F P (st * n) -> Z.of_nat w <= st ->
  0 <= P -> P + st * n <= 2 ^ 64 ->
  cells mem P st w n f -> cells mem' P st w n f.
Proof.
  intros F mem mem' P st w n f Hag Hd Hw HP HPn Hc i Hi.
  assert (st * i + st <= st * n) by nia.
  assert (0 <= st * i) by nia.
  apply (cell_agree_out F mem mem' _ w _ Hag); [intros x Hx; apply Hd; nia | nia | nia | exact (Hc i Hi)].
Qed.


Lemma cell_write_same : forall mem a (w : nat) v,
  0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell (wbytes mem (zw a) (Z_to_le_bytes w v)) a w v.
Proof.
  intros mem a w v Ha Haw. unfold cell.
  destruct w as [|w']; [reflexivity|].
  pose proof (rdn_wbytes_hit segs (Z_to_le_bytes (S w') v) mem (zw a)) as H.
  rewrite length_Z_to_le_bytes in H. apply H. rewrite u_zw_small by lia. lia.
Qed.

Lemma cell_write_other : forall mem a w v (b : Z) bs,
  cell mem a w v ->
  0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (a + Z.of_nat w <= b \/ b + Z.of_nat (length bs) <= a) ->
  cell (wbytes mem (zw b) bs) a w v.
Proof.
  intros mem a w v b bs Hc Ha Haw Hb Hbn Hd. unfold cell in *.
  destruct w as [|w']; [exact Hc|]. destruct bs as [|c bs']; [exact Hc|].
  rewrite rdn_wbytes_out; rewrite ?u_zw_small; cbn [length] in *; try lia. exact Hc.
Qed.

Lemma cells_write_other : forall mem P st w n f (b : Z) bs,
  cells mem P st w n f -> Z.of_nat w <= st ->
  0 <= P -> P + st * n <= 2 ^ 64 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (P + st * n <= b \/ b + Z.of_nat (length bs) <= P) ->
  cells (wbytes mem (zw b) bs) P st w n f.
Proof.
  ltac2:(KReplay.run1z (kr_t_MemRel ()) [] "#%#Ip%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;Q10Q11Q!sD%S18O1pB1000g002]S19Q19g003;Q!s1$Q19!sE%!s=&ZS1:Q18!sr$4:S1;f7f6f5f4f3f2O6g005TS1<g0060S1=f5O1f6O2Q!s9%PS1>f8O2S1?!s8&nS1@f9g007KS1Af8f6O2O2g007hg008ES1B!uV$!uN&CQ1BQ!uF%DO2S1E!t%$Q1>f5O2S1F!s3$@f6Q1=g008cS1GQ18f5O2O1O2Q1E!t&$9CS1H!sQ&<Q1Af;f9O2O2f7!su&@f7Q1=Q!sc%6!sc%f<O2O2!u}%9]S1I!tG&0O2S1Jg00:8S1Kf0f;!u8&:TS1L!sj&9O2S1MO1!sZ%!t&$M!t`%Lf>!s=-f>O1!sc$;9Q1CQ!u[%NQ1K!sE$C!ud'!s?$!s<'EO2!wi%!s+%S1O!sK'CO2S1Pg00;aS1Qg00<=!s|%f1O3pB0000i202HapB0120S1RQ1PQ1Q!sf'!t$+S1SpB1!sI$TQ1IQ1FQ1Kf5f@!vN'Q1AfCf6O2f!tr$AfCfA!vp$4!vD&7O2S1UQ1Kf8!sI%9!s%+g00<aS1Vg00=AS1Wg00=mS1Xg00>YS1Y!sI%?BS1Z!s1&kS1[!s1%@TS1\Q!s%'g00A3S1]!yB%^O1S1_O1S1`O2S1aQ!s[$Q1]O2S1bO3S1cQ!t+$Q!t#'ARS1d!s7$BQ!|o4!s%~!s%f6!~J%!s$~!s$2S1eO1S1fO1S1gO1O2S1h!vg%!w-'_O2S1i!s4'^O2S1jO3O3!sL'!sU2\Q!x#$2S1kQ!sO%O3O3g00B;S1l!{{$BgS1mQ1WO1O3Q1:!s0$g00CGS1n!sj$n!x6%CeS1oQ19f4O2S1pf2g00DCS1qQ19O1O4S1rf1Q!sI%3O2O4g00DaS1s!sF$g00E?S1tg00EcS1u!s;'FNS1vg00FmS1wQ1wg00GMS1xQ1tQ!sL&Q1vQ!sB$Q1xg00GmS1y!sB:HQS1z!t}%I<S1{!u6$>O2S1|g00I_S1}Q!s<&!}}$~!tt$JFS20O7g00JfS21Q1wO1!tN=KH!s?7O5Q!s`+!tl8Q!tg$Q1|Q1}g00Kl!s4$~Q17O3S22O4Q20O7O8O8S23Q!tTA!t1ILOS24!s7$4O2S25!t1&S26!t,`!sz&!#95%2S27g00M2S28!sA%g00MYS29!sF+:!tG&!tDa5Q1}!tJ'3O2S2;!s}4!sf>g00N>S2<!s1&aS2=!s|$;Q2!wF$>Q2;O3S2?!t4$!sB+:O3!w_-O8O8g00OD!t6,xO2S2@g00Off0!{y$PXg00Q2S2Ag00QRS2B!|t$R2Q!s8$RLf0f2O2Q2BO3dg00S8!zc%f1O3O4S2Ci214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7!tD$!s%+PQ1S!#:4%2D!#9T%!yL$EQ1Kf3f4O2Q1<f6f3!#:;-4f5O2S2F!sQ%G!s9%6O2O2S2H!#<,-!s+2124!s+$5!s+$6!s+$7f0Q1=fFO1fEf:fGf5f7f1f@O8i287__arith!ui$8i292H0!u=$9i2:1H!s1$:f1f0O2n20010!s#$12!s/&i2;6__sat1!sg$;i2<!s6%2!s6$<i2=5cstr0!s5$=i2>4cstr!s4$>!ue,>f1O2f>!#<z$>!#@I&!#?t&:O2S2IO!#?t,2I!#?t&?!s=-f?!s<%NQ1OQ1RQ!#>;%!w9$6O2S2JQ1Kf6fA!#?~+AfDf7O2O2f5Q1?Q1Kf9fD!#>-0!s%$VQ1WQ1X!#<o-!#8`'g00SWS2K!s1%T@S2L!sE$4g00Ta!s<%UBS2M!s<$B!}t&Q13Q!s9&>O2O4S2NO!}4$O!#9X,!s%%`O1S2PO1S2QO1S2RO2S2S!#:9$!t]6Q2OQ1k!sE>K!s+$NO2S2TQ1a!sP5!#?:$CO2!#;822RO1S2UO2S2VQ1bO3S2W!t5<S!sH$!sE;!sz%2QO2S2X!s4'PO2S2YO3S2Z!tb9!#@v$gO1S2[!#5Y$\!t='YQ1iO3S2]!s`3aQ2V!st?!s%~!s%~!s%%!u|$!s$~!s$ES2^!wO%_!w6-XO3S2`!xi6c!s:2!x,+1jQ!xg%a!yG<k!yf+!sa%!t?+b!sa$!s$=Q1lO2Q!#Bh3!#B]$Q!#B:$!s1%oQ19!#6w$bf3Q!#B^'O4Q!#BJ%!#<O:!#?>fQ!#=e'S2c!#=h`!#<Z14!s/$!#?@+1S2dO2S2eO3S2f!#?&g7Q28Q2e!srg!v'&7!tfh<!s+$5Q2fO3!s}$2!s}J!#CQb:!t<$!#B$O!up'>!#AO1!s$'Q2@Q2C!#@K$!#@?$!#@6$!#@-$!#?~$!#?v$!#?n$i2?4__x!s:%?!t/$!s%-!#?s'!#?^/2f3O2f2!#<w$2!#?X$Q1Kf4!#Vj$!#WW&8Q1Af5!#W+$Q!#W|,9O2S2gQ1<f9!#WC'>Q1Af8!sR%!#@H=!#@`O!s+$?f0fFfIQ1=fGO1f;fHf5f7f9f1f2f?f@fAO=!#@e&@2H!#CN$@!#@k$!#@`<!#@V$!#@L$!#@C$!#@;,!uB$?f2!#Y%%UcfBQ1@fAQ1Af@f3O2O2f?f=f3O1f<f;f:f3f!#@Y/;O2S2hO1S2i!#@\,h!#6A$jQ1Lf@O!#@_,@!s?%k!#@b3UQ1Kf7fBO2S2l!sV'@fFQ1AfEf8!#DW$mO2f6Q2gQ1Kf:fEO2S2n!xu31!#@kA!#>m&!#@a$3Q!#@4$!#>u=BQ1f!u+%o!sh'TQ2X!sU4!sE/!#@=5!sE0b!t;=29!t>$S2p!tC%qQ!#?y3!sq,X!tW7!u`,Y!sE@1j!sEAkQ2VO!#:>,!tD'1b!#Aa%rO!#:;T!s+%!#:#$f2Q2bO4!#:M+pf3!#:R%6O2S2s!#:H~!#:H0!#9H&!#QB&!wA$t!#:]'u!t2g!#:]$7Q2:O3S2v!t'+w!#8`fv!#QT%x!t91eO3S2y!t9+z!#8tCc!vll12!vl1{!tT+|!ugg;Q2yO3S2}!#;L/S2~!u7g!#;,&S30!#;0O!ti+vO3S31!#;>i!#;6$i2A4__x!s:%A!tC$!#;G32J!#7|+3f4O2O2S32Q2HQ2JQ2g!#;3%6Q1Af7!#;3/U!#6q+8Q1Af9f:!sc%3!#;&r!s+$Af0!#lN+DO2O1S34fEfGf<fIfJf5f8f9f:!#;='>!#;=&B2H!#WW$B!#;C$!#;=U2iQ!#:7+!#:$7!#9w%@Q2mQ1=fD!z~$35!vI$!#9v$!#9m8!#9pN2d!#9p%S36Q!#R[>36Q1i!sEAk!sEA!#9c42q!sN'!#TG02UO1S37O1S38!uk%9!#8q7!#P|,2pO1S3:!#UW$!tA%9!#8m$3;!#9P;!tD$38O2S3<!us$S3=!u8<<!uW$S3>!#;,;V!sH&?!sH<SQ2VO3S3@!sH<X!u'&A!u'<a!wm:!#O~7!sY'!tg%BO!#<q=!uu$C!sH>!xN'!t?+!#<f7O!#<t6!zM8!#V&~!#V&~!#V&/!z1$!s$~!s$AS3DO1S3E!|3%F!y['!~>/!#;A$!~C+G!yT7!s`+3G!~C7!sE0k!sEA!~C>2TQ39O!}{@9Q!wIV!s%~!s%U!u9~!u9~!u9&!#EO%eO1S3H!z<E!s$~!s$~!s$R2Q!#974!#cl~!#cl~!#cl3^!uwF!s$~!s$$2S3IQ!#<f33IQ!#<X4!w>-3EO1S3J!sf%K!sG'!#=g$7O2S3L!#c~$3M!x'~!x'~!x'E!}f%3D!w%F!s$~!s$+2S3N!x&'L!#?V%O!#8x:2V!#U&'!sE/K!sE,!$+Q&!x$~!x$~!x$HE!vtF!s$~!s$+2S3PQ!#F333PQ!#E}4!wH~!wH~!wH53J!v6F!s$~!s$$2S3Q!{W'S!#LN63QQ!#I~3!|2,Y!#qT%!sY3!#wO3!#5u+a!sY8NQ!#J74!|y~!|y~!|y;!s\V!s%~!s%U!#Bk~!#Bk~!#BktS3R!za'i!#997I!sE,!#KR53NQ!#RA3!sx,j!#Lk7P!sE'k!}Z:!sE&b!#hu0!#DS~!#DS~!#DS4!|N~!|N~!|N+29Q1g!yrF!s$~!s$~!s$O2!#ZQG!s$7!#p[1O!#p]9pf2Q2s!#pX,!$'u$oQ19f7O2O4O4S3S!#pXd!$#&D!#p8D!#oUD!#ndCg00WHS3T!#mRU!#mD$!#nI&!#n#G{Q2tO3S3U!#m0/!$'Na!st&!$'CK!#pAC!#o^D!#o1-!#q,V5!$-D/S3V!#p$H!vd%31Q25O3S3W!un0!#p$2!#p-^!#o~$i2C4__x!s:%C!|+$!#p77EQ1?!#oZ%2F!$+_-5f6O2f5!$+_$5!$#`$Q!$\\'5Q1Af6!$\\%:!s^'f:f;!s[%!s8+;f<!$+x0<!sA+!#po%<!#q5+!$,8$=f;!tW,@f;Q1Af<f=!t9$>!sQ&!#qBU!#qTU!s+$Cf0Q!#qK$Q1=fHO1!#qR'7!#qT%=f>!#qV$fBOB!#qX$!#qR~!#qR->fA!#qB1!#5z$!#5v+oQ19f1O2!#5LB!{}-30!z:C!t8$!#vb%f1!wU-124f0fEf?O2!v#~!v#6@fA!#vH+@!$cp$S3X!#tZ7!vA3!$=z,2O2f1!$=w+!vSC!#}7I7O!$9Z0S3Y!w3,Y!~GI!u3'!ub$0f1!|d/@f1f2!|$3!{D+!z~'>O3!wZ~!wZ3HQ1<Q35!$Mj&3XQ2m!}y$!#y/T3LQ1b!#Fv12VQ2Y!s:3SQ3L!s:5!sN-2Z!sC1YQ1!$E-3i!sW%2a!#?i7!tn:2X!sm+3M!u34jO3Q3O!#@YB!#@$~!#@$,!$05a!$0#1tO3S3Z!#=UI!#@9W!|T'3ZO3S3[!tM$e!#@GNeQ2{O3S3\!#@Go[!#@GO!#?[D!#?-,!vEW!#?7%!v7I!v%%!$0f+7!#?`n!#?XD3!~p$!$]S&9!#?@04!#?V$:O2O2f8!#>k+f9O2!$1@$!#?i0;!#>},JQ1<f:!s\%!sv&Q33f;!$uK$!s^&<f=O2Q33O2!$1Ix!#>s&fGQ34fE!#>s4!#>q$!#>m$?!#78fO!s4%9!s+$:i2D2Hi!sr$Di2E1!s1%EQ1;g00Wlf>g00Y8f8O1f7O3f=!$Ef%9O6ei2F2Hd!sV$Fi2G3Hbn!s3$Gi2H2Hb!s2$Hi2I3HP!s?%Ii2J2HP!s2$Ji2K2Hw!s2$Ki2L2Hc!s2$Li2M2bs!s2$Mi2N1!sn%Ni2O1f!s1$Oi2P1!sw%Pi2Q1!sj%Qi2R2st!s2$Ri2S1!t5%Si2T3mem!s3$To").
Qed.

Lemma cells_write_cell : forall mem P st w n f k v,
  cells mem P st w n f -> Z.of_nat w <= st -> 0 <= k < n ->
  0 <= P -> P + st * n <= 2 ^ 64 ->
  cells (wbytes mem (zw (P + st * k)) (Z_to_le_bytes w v)) P st w n
        (fun i => if Z.eqb i k then v else f i).
Proof.
  ltac2:(KReplay.run1z (kr_t_MemRel ()) [] "#&Bsp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;Q10Q11Q!sD%S18O1pB1000g002]S19Q19g003;S1:Q!s4$Q19!sH%Q!sC'4:S1;f7f6f5f4f3f2O6g005TS1<g0060S1=f5O1f6O2g009]S1>Q!sA%PS1?f3O2S1@g00:8S1Af3f5O2O2Q1<Q1?f9O2S1B!sU&nS1Cf:g007KS1Df9f7O2!sz$7hg008ES1E!ut$!ul&FQ1EQ!ud%GO2S1HO2!u&$>!t&&0O2S1IQ1Af0f9!sp&:TS1Jf;O1!sJ%Q1=f;O1!sA$;9Q1FQ!sq%KQ1A!sE$F!tx'!s?$!s<'HO2!vB%!s+%S1L!sK'FO2S1Mg00;aS1Ng00<=!s|%f1O3pB0000i202HapB0120S1OQ1MQ1N!sf'!t$+S1PpB1!sI$Q!uI,4O2S1RQ1Af4f=!ti&CQ1Df@f5O2f@O2!s3%>O2O2f3!s\&6O2S1SQ1Af7f@O2S1T!sx,?O2S1UQ1Af?fA!sx/D!wb%VfDO2S1W!s9%B!s~$;!sb&AO2S1XQ1AfB!sL%Y!yY+!yP%<aS1Zg00=AS1[g00=mS1\g00>YS1]!sI%?BS1^!s1&kS1_!s1%@TS1`Q!s%'g00A3S1a!xe%bO1S1cO1S1dO2S1eQ!s[$Q1aO2S1fO3S1gQ!t+$Q!t#'ARS1h!s7$EQ!|X4!s%~!s%f6!~3%!s$~!s$2S1iO1S1jO1S1kO1O2S1l!vg%!w-'cO2S1m!s4'bO2S1nO3O3S1o!sO'!sX2`Q!x&$2S1pQ!sR%O3O3g00B;S1q!}3$BgS1rQ1[O1!s?$3ZS1s!s5$g00CGS1t!so$t!x>%CeS1uQ19!{u%vf2g00DCS1wQ19O1O4S1xf1Q!sI%3O2S1yO4g00DaS1z!sI$g00E?S1{g00EcS1|!s;'FNS1}g00FmS1~Q1~g00GMS20Q1{Q!sL&Q1}Q!sB$Q20g00GmS21!sB:HQS22!u$%I<S23!u9$?O2S24g00I_S25Q!s<&FO2S26!tt$JFS27O7g00JfS28Q1~O1!tN=KH!s?7O5Q!s`'!tl9Q!tg$Q24Q25g00Kl!s4$6Q17O3S29O4Q27O7O8O8S2:Q!tTA!t1ILOS2;!ub$4O2S2<!t1&S2=!t,a!sz%!#8c%2S2>g00M2S2?!sA%g00MYS2@!sF+A!tG+B!tGa<Q25!tM'3O2S2C!t$&!wAHg00N>S2D!s1&aS2E!s|$CQ2>O3S2FQ2CO3S2G!t4$!sB+AO3S2H!u9+IO8S2JO8O8O8g00OD!t?+20O2S2Kg00Off0!|0$PXg00Q2S2Lg00QRS2M!}0$R2S2NQ!s;$RLf0f2O2Q2MO3dg00S8!zr%f1O3O4S2Oi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7S2P!tG$!s%+MQ1P!#;^%2QQ!#;H$3!~]$2RQ1<f6f3!#:Z-4f5O2S2S!sH%T!s9%6O2S2UO2S2V!#=S-!s+2124!s+$5!s+$6!s+$7S2Wf0Q1=fGO1fFf=fHf9f;f5fAO8i287__arith!uk$8i292H!u[%9i2:2H!uu%:f1f0O2n20010!s#$12!s/&i2;2H0!sL$;i2<1H!s1$<!sW?=6__sat0!tA$=i2>!s6%1!s6$>i2?4cstr!s4$?!v6,<f1O2f<!#>d$<f:!#Bg$Jf<O!#AF,<O1O2Q1KQ1LQ1OQ!#?e-5O2Q1Af5f>!#AM+DfAf6O2O2f4!sL&7O2S2XQ1Af8!#?9$!se'@O2S2YQ1Af@fBO2S2Z!sk,Ef:O2S2[O2f<!sU&!sI$\Q1AfCfE!#Cb%!s%%ZQ1[Q1\!#=}&!#>-'!#9w4nQ1pO3O3S2]O3O3Q1qO2Q!#9`'Q!#9[%!#9P$!#9$%2O2S2^f1Q1yO4Q!#9$%!#3&;!#5teQ!#4C,_!sug>!su+`!suaA!su$!#5/O!tR'F!tR+a!#4N$O8Q2KQ2O!#3A$!#35$!#3+$!~|%!~t%!~l%S2b!x\,2QQ1@!s%$<f5!~F+?Q2SO2S2c!~&MS2d!}|%HO1f>fI!}z$6fBO7!}o'@2H!t\%@!}u%!}8=!~1%!}i%!sL?212=!}J%!}B-!{W$=f2!}5'=!}5/=!}58SQ1Af6f?!#5<-Bf>O2fB!~+%Bf@!};$5!|K&8O2S2eQ1Af9!sI%>Q!#Hy$AfC!sk/F!|u%ffFO2S2g!s9%DO2S2hO2f=!st&!sY$AfDfFO2Q2PQ!#5f&IO1fHfFfJ!vj$1fCO8!vj'A2H!xB%A!vp%!vjB9!#5{B!#50&B!#5@$!yR%B!#582>f:O2!#4M$Df>f<!w%'>!w%/>!w%72XQ1T!we,Cf?!vn$6Q1BQ1Af:!uz%>Q2\Q1Y!sN,GfCO2S2iO2f!#5=&D!vK%EfGO2Q2bQ!z5'JO1fGfK!vI$2fD!z5,C2H!{_%C!vO%!vIB!z[F212Bi2D!vI%3!s6$D!z?3?f;!#Rs%ZFf5f<!s1%hS2jQ2NQ19!s:$3g00[KS2k!sH%O2Q2kf6f=O2Q2LQ!sQ+7f>!sQ%hS2lg00WlS2mfFg00Y8S2nQ1CfEQ1DfD!#8R$oO2O1g00]AS2p!w1&3!sK&VO2fCQ2LQ19f1f?fAf9O1n!uZ'20000O4f1!tG&8f?O3S2qg00^>S2rQ19f@Q1!#U\$!#UR%C!#Vn'!{X&1O2!{/%hO!#:e,G!}G&2lQ2mfJQ!u,%IQ1DfHfDO2O2O1Q2p!x`%!t}%!sC&3!y@$GfCO!#3v$;!s+$<i2E2Hi!s2$Ei2F1i!w~$F!y[$YQ2Z!tc/EfAO2S2s!#;/$DfE!u+-?Q2f!wc$^\fIQ1CfHQ!z-$FfBQ1JfF!{A/F!#Fd$t!#=V8!~B$uQ1AfFfHO2S2v!s`'CfLQ1DfKfGO2S2wO2S2x!#3T,!sS$yQ1AfIfKO2S2z!s{,JO2S2{Q1AfJfLO2S2|!s{,PQ1DfO!sY%}O2S2~O2fF!s_&LO2S30Q1AfMfOO2S31Q!#C{/!#=|1!#=p/g00SWS3!#Gq%T@S3!#M_$3g00Ta!s<%UBS34!s<$E!#Iu%Q13Q!s9&?O2O4S35O3O2S36!#Qa,dO1S37O2S38O3S39O3!tP1!#VH'j!w2$3:!s?&!t[$Q35O2S3;Q1m!#?V$!s`-!sP,;!#?|%!sE=fO3S3<!tI;2@!tL$S3=!tQ%>!#Sv3`Q37O1S3?O1S3@O2S3A!s{$!sx3!#A_'e!u$$S3B!td;1m!uJ7!#BH/!sE?pQ3A!sE%!s}2f!uc&C!#Un&!s$/!#C6@!#C+$!#CA$vf3Q!#UW'O4S3D!#CA~!#CA+!#NY$>!#NY$3E!#A+&3F!t'D!#CqaD!ve$E!#P>$3G!t[1;!s/$@!#Rw'!y<$HO3S3I!tp+J!tNC!u:F!tpE2CQ3IO3S3K!tp$!#VY&S3L!wDg!#Eq&S3M!#EtO!ti+EO3S3N!sl+O!#F&&!#F0R!s+$7!zH$!#F6-!#9R&2f3O2S3PO2Q1RQ2V!s@,5f6O2S3QO2S3R!#8^$f5Q1Df6f8!#8P$HO2Q1S!#6R+7Q1Df8f9O2S3SO2!#hY0!s+D!#R>7f0fQfOfSfTf9fCf6f=f<fIfJO;!#@1&G2H!uZ%G!#@7$!#@1A!#CzE212Di2H!#@1$4!s6$H!#@1&!#:s$!#:d42uQ!#:Q%CQ2x!#B2%!vB&f5Q2yQ!#:7$2{Q!#9|%CQ2~Q1=fN!sN,FQ30Q!#9b2!#9e9!#6X43@O1S3TO2S3U!#61%V!#8p;2!}:$iO1S3WO1S3X!tT%!t%%U!#5O%Y!#62:3AQ!#9y$Z!sH>!#9?5!#7{/pO3S3[!sg<8Q1e!sg>m!tr&\!#8E=38O3O3S3]!sH&2]!sK,3CO3S3^O3S3_!#8&P!#fA$!#TE,5!#o7$!#fb'3`!#TLg=!#5\d!#6Hf!#5eD!#58,!#6/W<!#Uq03a!#6/I!#9^$NQ2<O3S3b!#7l/O8S3c!#61`i2I4__x!s:%I!x]$!#6B1R!#6'+!#a%$3d!#G?$!#`g&7O2S3eO2Q!#6?29O2S3f!#6B/f:f8O2S3g!~|&1Cf8Q1Df9!#^K$S3hf;O2S3i!#x33!#6^^!s+$If0fQQ1=fRO1!#6k';fC!#6k&fLO!#V%$8!#6gt!#6]-O!w@%;!s+$<!s+$Ef9f0f8f7f6O9i2J1e!s=$Jf0O1g00`@Q2q!s0%Yf9f@O2g00a@S3j!#V^$@!wV$f@!#|T$Q!s=%:!#yE%fAf:!#~W$CS3k!w='DfF!w/%l!#NH$f!xA&gQ3lO2O2f0Q1Af;fB!t:%`!s^,Gf<O2S3m!#Sd$iO2S3n!#89&i!s;$3mO2S3o!#9=<!#{6&HO2S3p!t%,Kf@O2S3qfKO2Q2w!#U%$!#z~%KO2S3r!#9S21DfOfDO2S3sfOO2Q2}!#9W=!#LA:!#z9~!#z9}!s%5kO1S3t!#yXB!s$~!s$%2S3u!#:~&!#NR$!#P&$4Q!#OU$Q3;!#;94!wK~!wK~!wK5!#Ik%!s%~!s%~!u6%3=!xSF!s$~!s$~!s$JS3v!s/$!#DZ';!#U1/1`Q3TO1S3wO1S3xO1S3yO2S3z!{=~!{=~!{=D!{:~!{:~!{:,3X!x_C!s$~!s$$S3{!sKE!s$~1S3|!#7@$}!zX'!{62yO1S3~O1S40O1S41O2S42Q3zO3S4!{<<!#5C~!#5C~!#5C-!w_~!w_G!s$&2S44!w`040O2S45!#ak7!#;r~!#;r~!#;r2!zR$!s$~!s$H2S46!#85&z!#dS'!#7j~!#7j~!#7j~!#7j~!#7jC2@!u9~!u9~!u9'2@Q3W!zMF!s$~!s$~!s$~!s$r2!~J-U!~J4!#bN13xO2S47Q42!sP5!#LQ&47!#a\$48!sH>!#`s6!#3]&3{!#44$9!sU-fO3S4:!#8F~!#8F~!#8FB!s%~!s%~!s%&3=O1S4;!z%F!s$~S4<!sKE!s$~1S4!#{A$4!|?2wO2S4?!#z%6!{F,?!{F&@!|?5!#k13!#F-13?O2S4A!}q8!sP'4!#k}%4B!sH>1eO3S4C!tr3!uD'38!#|<7!#Fv,!wG&2S4D!sZ-!uN$E!~g;1e!#?F64>Q!#~434DQ1g!#37;v!#4v,1m!v'$S4F!#34~!#34~!#34B4!#W5~!#W5J2Q!#q:3!#De'1n!xg&GO!$&=&!#IC+p!sB&HO3!s$S!#qWA!$&V&2!#qW%6O2O4f1Q3`O4S4I!#qR~!#qR&!$T2Cg00b:S4J!#p>U>g00b^S4K!$H,+O6!$$Bf!$T,'4L!$&>fHQ2CO3!$U=/3HO3S4M!t6+N!t6Da!tXaGQ25Q!t?+!srD`!ung!$ZW&!$Z:&1O2S4OQ4M!v'&9!t\K!wyE4O!vi+P!suaAQ2?Q3!xp,Q!suD!$2D+!$ZG&!s$7!#vtR!#vl$i2K4__x!s:%K!vn$!#v}62R!$Ac%4f5O3g00cES4R!#uH$!#wB%2UO!$?s,5f7O2!$UC$Df5f9O2S4SO!$Aa,6f7O2S4T!s[/7f8O2S4Uf7!s^%7f;O2S4VO2Q1B!#w~%>!#wQ$=!$/?,UQ1Af=!$LG'?f>O2S4W!#t>$!$oI/>f?!$IQ-@!$/aS!#xSg!s+$Kf0fT!#x[-HfSf9f;f<f?fCfDfEfFf6fIfJf1f2fLOD!#xg~!#xg'3i2L1l!s_$Lf0O1Q1<fBf;O2g00cbQ3nQ!#vTA!#vK'2wfKO2Q3q!#vB&!#v942}fOO2Q3s!#v0:!$0^7UQ4A!#;N'3V!#?X0lQ!#BR31lQ!#BD31lQ!#;q$!s:/pQ3U!#<,'1lQ!#;w2!#;S:!$>f~!$>f$>!$[%/!srC!#;2WAQ4K!$+J+!#;,D!#:XD!#9jD!#5RE!v5C!#6I,!#9jM2I!#6<bQ1!#5z1<!$=7$!#5}'3O3Q!#5x11D!%$H/CQ2Uf4O2Q3eO2Q1A!#5U$!s/%9O2Q2e!sM&3S!#5n$XQ1Df8!$,|$!#4@jf0fQfHfOfSf9f<f?fEfFf5f1f2O<!#3w~!#3w+!#3r+i2M1s!s]$12M00021112L!s'$!sS$MQ!$+k%WQ2o!vc,o!$X|$V!$W0%UcfGQ1CfFQ2[O2fDfBf:O1!s8&sO2Q2p!$VB%4Yf?f:!w2$1JfDO!$Rb,D!#?2$Z!$Rb8=O2S4[!#9l$FO2S4\!s`'CfJQ1DfI!%%t$S4]!$hZ$UQ1Af@fIO2S4^Q1>Q!$Rg$HfJO2S4_!sd,NQ1DfM!%%Z$S4`O2fDQ!$Rw$KfMO2S4a!z701!$,%=!#pk&4!#AN%b!#I|%c!#J`0?Q4b!#5K+e!s4$S4d!#5F'S4e!t/&!s/5!$S_9!$&Q/!#Bz%!$&V%S4fQ4?O!#R43!s`'4f!$?3?4!$OP$O3S4g!#Px8!#D9/h!t^'6!uM$!#QT:3t!sU%i!sU,!#UA%~O2!t<%j!u_:;!uD@3;!uD:!$TE<4;!tZ%kQ4cO3S4l!wt1iQ4!v;=?!t[7!uL+4?!$CP$4m!sH;3U!sg$S4n!sH<8!t1:4d!sY;1pQ45!vc%o!u-91p!$EX&3^O3!s$C!#<s1!s;'!#<y%!#Q&~!#Q&'g00WHS4p!sd83J!$ACGI!$S{$4qQ25Q!$UJ'O7S4r!#=u|!#;q'O6S4s!#M+e!$Ua+4t!su`!u~%!$V{'4OO3S4u!t'+v!t'C!$Vfa!$XJ$!t?-w!v;aAQ2?!#PA-x!suD!$Zhf2CQ4u!#RY1S4y!vZD!$J4`3H!uc2z!yog!#R~+{!u6D!#W`+3OO8S4|O8!s$=!#S,X!s+$!#R}<!$Ek'3df3O2S4}!#Cs$6O2S4~!#@9'4~f3O2Q3dO2O2S50!$p3'7!#D[,S5!#?n'Df5f8O2S5!sU$3!t2'ff6!#Qx$6f:O2S54O2S5!$k,%Q4UO2S56Q1<Q!#D_&<O2S57O2S58!$G|$=O2S59!#@[%;O2S5:!t&%f:Q1Df;!$tf$Q1HO2S5;Q5:!#@M$AO2S5<Q1X!$Ha$?O2S5=!#@J+!u#$!sL$O2S5>!#S`{!s+%!#SfFOfMQ1=fPO1fFfQfR!#Sf%=fAfBfCfDf5f6fGfHf1f2fJOES5?!#Fr$i2N2H!xi%N!#F~$!#FxA!$vtE212Hi2O!$]C$5!s6$!zE%?!#ET&!#EE44[Q!#E2%CQ4]!%#^%O2S5@!$\v$<Q1UQ!#E$'!#Dw%CQ4`Q1=fL!sQ%A!sQ%DQ2{Q!#DmL4b!#Rk%!s:28O3S5B!s=31pO3S5CQ4c!#=;,S5D!t&&!s/+!#D_;6!#nT7bQ45!s:23>Q5!#U7+5C!s/&!#FT1!#AJ+2!#D~@5!#q}6!sE08!sE7!#AX31lQ!#q&3!$_&-!#A9$!sE=7O3S5E!#Az4!$_]7g!sp<pQ!$CG6!sE/!uE&!s?2f!s^&!s$C!xF&F!xF'F!#Bg~!#BgDQ!#AcE!#@uC!#@HD!#?ef!#?8D!#>cf!#>'f!#=VD!#=%,!$`I2!#<Z~!#<Z%50Q51Q53Q55Q56Q58Q59Q5:Q!#:G$!#:>$!#:5%CQ5>!%4$$!%Wz+5G!#:/~!#:/>Q!#9T&!#9Nt!#9DR!#WP-E!#=F$!#9E;!#W>-I!sR%I!#9FN4:!#7g0AQ47!#41+n!s4$!#3b,J!#3b&J!#3b-!#3^~!#3^6!#MyU4OQ!#xw0S5K!#3>d!$m/D!#tkF!#LG'5!#yf`4O!#tk05!#3TC!$nSO!#I06!#3Jw!%9$&4!#e{-2c!#H/&Qf5O2S5NQ5!%5V+54!#er$;f:!#IF&!$|5&;O2S5O!#3m%!#f5$!%LH$!|N,!#G~%<O2!#sye!#FyFFfO!#Fy&M!#Fy'!#Fw&5fGfHfJO@!#4>~!#4>'2rQ1:fDQ1!#K'%Q1CfGQ2fO2S5PQ1=f0!#F#$Q!v^$i2P1n!t4$P!#G>H5H!#G>,R!#G>?5I!#G>,S!#G>W36Q1!#_#+!#G0'!#E_:47!$V~$5T!s=3!#Cy$U!s]'8Q5E!#BJ7V!#5f&!s/4!#I$2!#ct-!$Cs-!#cC1!sN/!#D\5!sm07!sE7!%:,3!sY/!#H<5!sE0!%#Q=4f!t?7!sE/!#H[8!sE+!t'0!#gG14k!#JV-!s:&iQ5!#xg+!#eA4!s/&2!#JB64iQ5T!tZ55!#MJ3iQ!$G|3!#Le+8!uI74i!#Jj44iQ!#J=,4o!#dYG!s$,!#dc~!#dcIQ!#d^9!#]nE4u!#d[$5W!#d[/Q4w!#xCD!#<r~!#<r+!#<Ea!uO&I!#zgI!#<dD!$3jD!%+[f!$4%O!#JH~!#JH9!$~i-3f7O2S5X!#_g'Q1<Q4}Q5XO2!#}L'8f5!#>O-!%+:&Q4Tf6O2Q!%+6$!#_L$V!#`c'5!#}M$!#>?$Af=f<O2Q4W!#>a%!#>7%>!$3u+!#_4$>!%%$$UQ!#KV~!#KV@!#>d:!#^_=!#>n~!#>n&g008cQ18Q4YO2S5Yg00d<!#}H%5ZO6!#?6-!xP,CfGQ3lO2S5[Q1=fEO1O2Q5P!wl%5QQ5[!#BW$!#?>F!s|%5@Q5H!sf&RQ4]O2!#??6!sR&AQ5I!sR&SQ4`!sR$!#_XR?!$Lt$5!s=41nO3Q4m!#7o,!sf15!%>o3!$QN3!#9i+U!#<4?3U!#^n?3U!#=X9!%?$@!#_I7!$OT-!#xh:n!#aM0!%=v'!sN5!u+&!%=y4O!#;I:!#;Eo!#\wEt!#:#d!#\3E!#[Ge!#p^,!#=JV!%=6$3K!#:k'!#{TEKQ2<!#tg$!%Lw'!%~9$!#8r~Q!#qm,Pf2O2Q1Df2!#Oa$]!#8,+]!sA$3PO!#Or+4~O2!#P=%5NQ!$En'Cf5!#P5%!%>&%3g!t1&3i!%=|,<!#Y;$^!t1,^f;O2Q3hO2!%>-r!#88'!#oq5<fAfCfD!#Or%>!#Or~!#Or'5YQ5ZO6!$8j%@i2Q3Hn!%>$$Q!$7i$R1bi2S1rn10212R12S!$7p&J1112P!s_$R!s+$S!s+$9!s+$:!s+$!%P:$!%?7%!s+$FQ1;Q2mf<!%dz%;Q1Df:!%x|$!%dz$9f5O2O3f;f:f9f8!y1$L!s+$kf0f7O2f6f8f0!%g#2!t+%O6ei2T3HP!#Qi$Ti2U2HP!s2$Ui2V2Hk!s2$Vi2W2Hw!s2$Wi2X2Hc!s2$Xi2Y1v!s1$Yi2Z1!sT%Zi2[1f!s1$[!s+$Pi2\1!sd%\i2]2st!s2$]i2^1!t;%^i2_3mem!s3$_o").
Qed.


Lemma cell_read : forall mem a w v,
  cell mem a w v ->
  exists bs, rdn segs mem (zw a) w = Some bs /\ bytes_le_to_Z bs = v mod 2 ^ (8 * Z.of_nat w).
Proof.
  intros mem a w v Hc. exists (Z_to_le_bytes w v). split; [exact Hc | apply bytes_le_to_Z_of_Z].
Qed.

Lemma cell_read_small : forall mem a w v,
  cell mem a w v -> 0 <= v < 2 ^ (8 * Z.of_nat w) ->
  exists bs, rdn segs mem (zw a) w = Some bs /\ bytes_le_to_Z bs = v.
Proof.
  intros mem a w v Hc Hv. destruct (cell_read mem a w v Hc) as (bs & H1 & H2).
  exists bs. split; [exact H1|]. rewrite H2. apply Z.mod_small. exact Hv.
Qed.

Lemma cells_read_small : forall mem P st w n f i,
  cells mem P st w n f -> 0 <= i < n -> 0 <= f i < 2 ^ (8 * Z.of_nat w) ->
  exists bs, rdn segs mem (zw (P + st * i)) w = Some bs /\ bytes_le_to_Z bs = f i.
Proof. intros mem P st w n f i Hc Hi Hf. apply cell_read_small; [exact (Hc i Hi) | exact Hf]. Qed.

Lemma bytes_read : forall mem P n f i,
  cells mem P 1 1 n f -> 0 <= i < n -> 0 <= f i < 256 ->
  exists bs, rdn segs mem (zw (P + i)) 1 = Some bs /\ bytes_le_to_Z bs = f i.
Proof.
  intros mem P n f i Hc Hi Hf.
  replace (P + i) with (P + 1 * i) by lia.
  apply (cells_read_small mem P 1 1 n f i Hc Hi). cbn. lia.
Qed.

Lemma u16_read : forall mem P n f i,
  cells mem P 2 2 n f -> 0 <= i < n -> 0 <= f i < 65536 ->
  exists bs, rdn segs mem (zw (P + i * 2)) 2 = Some bs /\ bytes_le_to_Z bs = f i.
Proof.
  intros mem P n f i Hc Hi Hf.
  replace (P + i * 2) with (P + 2 * i) by lia.
  apply (cells_read_small mem P 2 2 n f i Hc Hi). cbn. lia.
Qed.


Fixpoint fields (mem : word -> option byte) (S : Z) (L : list (Z * nat)) (vs : list Z) : Prop :=
  match L, vs with
  | [], [] => True
  | (o, w) :: L', v :: vs' => cell mem (S + o) w v /\ fields mem S L' vs'
  | _, _ => False
  end.

Fixpoint layout_within (L : list (Z * nat)) (size : Z) : bool :=
  match L with
  | [] => true
  | (o, w) :: L' => (0 <=? o) && (o + Z.of_nat w <=? size) && layout_within L' size
  end.

Fixpoint layout_others_disjoint (L : list (Z * nat)) (k : nat) (o : Z) (w : nat) (j : nat) : bool :=
  match L with
  | [] => true
  | (o', w') :: L' =>
      (Nat.eqb j k || (o + Z.of_nat w <=? o') || (o' + Z.of_nat w' <=? o))
      && layout_others_disjoint L' k o w (S j)
  end.

Lemma fields_nth : forall mem S L vs k o w v,
  fields mem S L vs -> nth_error L k = Some (o, w) -> nth_error vs k = Some v ->
  cell mem (S + o) w v.
Proof.
  intros mem S L. induction L as [|[o' w'] L' IH]; intros vs k o w v Hf HL Hv.
  - destruct k; discriminate.
  - destruct vs as [|v' vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    destruct k as [|k]; cbn in HL, Hv.
    + injection HL as <- <-. injection Hv as <-. exact Hc.
    + exact (IH vs' k o w v Hf' HL Hv).
Qed.

Lemma fields_write_other : forall mem S L vs size (b : Z) bs,
  fields mem S L vs -> layout_within L size = true ->
  0 <= S -> S + size <= 2 ^ 64 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (S + size <= b \/ b + Z.of_nat (length bs) <= S) ->
  fields (wbytes mem (zw b) bs) S L vs.
Proof.
  intros mem S L. induction L as [|[o w] L' IH]; intros vs size b bs Hf HL HS HSz Hb Hbn Hd.
  - destruct vs; [exact I | destruct Hf].
  - destruct vs as [|v vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    cbn [layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs' size b bs Hf' HL' HS HSz Hb Hbn Hd)].
    apply cell_write_other; try lia. exact Hc.
Qed.

Lemma fields_agree_out : forall F mem mem' S L vs size,
  fields mem S L vs -> layout_within L size = true ->
  agree_out F mem mem' -> disj_franges F S size ->
  0 <= S -> S + size <= 2 ^ 64 ->
  fields mem' S L vs.
Proof.
  intros F mem mem' S L. induction L as [|[o w] L' IH]; intros vs size Hf HL Hag Hd HS HSz.
  - destruct vs; [exact I | destruct Hf].
  - destruct vs as [|v vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    cbn [layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs' size Hf' HL' Hag Hd HS HSz)].
    apply (cell_agree_out F mem mem' _ w _ Hag); [intros x Hx; apply Hd; lia | lia | lia | exact Hc].
Qed.

Fixpoint list_upd {A} (l : list A) (k : nat) (v : A) : list A :=
  match l, k with
  | [], _ => []
  | _ :: t, O => v :: t
  | x :: t, S k' => x :: list_upd t k' v
  end.

Lemma fields_write_field_aux : forall mem Sb L vs size (o : Z) (w : nat) v (j k : nat),
  fields mem Sb L vs ->
  layout_others_disjoint L k o w j = true ->
  layout_within L size = true ->
  (forall d, (j + d)%nat = k -> forall o' w', nth_error L d = Some (o', w') -> o' = o /\ w' = w) ->
  0 <= Sb -> Sb + size <= 2 ^ 64 -> 0 <= o -> o + Z.of_nat w <= size ->
  fields (wbytes mem (zw (Sb + o)) (Z_to_le_bytes w v)) Sb L
         (if Nat.leb j k then list_upd vs (k - j) v else vs).
Proof.
  ltac2:(KReplay.run1z (kr_t_MemRel ()) [] "#&&Xp%1p%2p%3p%4p%5p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;S18Q10Q11Q!sG%S19O1pB1000g002]S1:g003ZS1;g00eVS1<Q!s9%;S1=O2S1>O1S1?g00f6Q1>Q1?Q1;Q1:O1Q1:!s%$=!s+'=g00fXS1@f:f9f7f6O4g00R2S1Ag00Q2S1Bg00h3S1Cf8f1f5f4f2O5g00QRS1DO3S1EQ1AQ!sM$i^S1Ff9f7O2Q!sB%G!t3$A!t6%k@S1Hf5f0O2f4O3S1I!tT'AQ18Q!u+%Jg00kWS1KQ1>f>f3O3g00l5Q1>g00lWS1L!s[%f1f0O4O2S1M!sI$9]S1N!sp$:f2f<O3!tE%f1f;O3O2S1O!v`%i202w'pB1120i212o!s2%!v~&i221d!s7$2S1Pg005TS1Qg006PS1Rf=O2Q!s5%nS1Sf>f:O2g007hg008ES1T!xX$!xP&UQ1TQ!xH%VO2S1W!sc$Q1Rf:O2S1X!s3$Sf;g0060S1Yf:O1O2f<O2S1ZQ1@g00WlS1[fBg00Y8S1\Q1SfAf<O2!y?$]AS1]f;!st%^O3fAf?Q1B!xY'g00m7S1_f9f8!tt$mWS1`Q1:f>g00o4S1af8f9O2f:O4f>n010!s#$2!{4%bO4!v1%!s+Mi231k!v[$3i241j!s1$4i251v!s1$5i261w!s1$6i271o!s1$7i284size!s4$8i292vs!s2$9i2:1LpB012:!{#=Q1@f9f8g00BgS1c!y]&df6O4!zW%Q1CQ1d!zz,!zY$!sA'FQ1d!zn+!st$!zS/JQ!zF$Q1df3O3Q1MO3Q!y_'!yY%!yS/!yN%!xR&<!x\&Sf=f:O2Q!xm%XQ1Z!uA%Q1@fBfAQ1df0O4Q1@Q1[fCQ!xS%Bf>O2O1Q1]f=!y#%eO3fBQ1d!xO-Q1_!xl'fQ!xH%1Q1af:f;O2S1gf<O4f1!xF3hO4i2;2Hf!t|$;f>Q1@fAf@!t&$c!t#$O4Q1_f:f9O2S1i!t@$!tC&p-0!tO-f0!sX'!s-'!t;1g00;aS1jg00cES1ki2<1zi2=1ln101129!sO%2012<12=f0g00oKS1lQ1li2>1bn0112>!su'pB212>!vH&B!vH&Af=!vH'<f;O2O3!vr$!vE0i!v<%!t{,af9f:O2f;O4!u09O4e!z5$!wo%!sn'@fEfDQ1dg00<aS1m!w8$f0O3S1nO4Q1k!tj&G!tj&FfB!tj'Af@O2S1oO3fF!x45?f>O2!ts'!s}$3f2O3S1pQ1af>f?O2f@O4Q1p!x<3qO4f0!s;+0!u'%!s+$9!s+$<!to$2!w6%=!s^$121!w6&7O1i2?3How!sR$?i2@2Ho!s2$@i2A3HSz!s3$Ai2B2HS!s2$Bi2C2Hk!s2$Ci2D2HW!s2$Di2E2H!}c%E!tU-3!s+$4!s+$5!s+$6!s+$7!s+$8!ty%!|q$<!}-'?!~JA<f;!#:F$Q1EQ1GQ1P!}$&?!}$+@!}$4!w^$D!w^&C!#6A$Q1^O3fCf?Q!#5CV!#5>$!#59$!#54$!#5/$!#5&$!#4z$!#4t$!uEA=f<!xb$>f9f8O3!#4e1!s?$:f9O3!#4n<!sJ$;f:O3!#4wE!sS$@f?O3!#5$S@!v~+A!v~9E!v~&D!v~/D!tB&Af@O3!w0~1!{Y$!sV+=f0!yfJ?f>!yf9B!uf+C!uf9!~F,!uf-F!yf~!yfG@f?!w8%Q!#A`':f9O4!ys:!sL,;f:O4!z$E!sW,<f;O4!z5N!s`,Af@O4!zBXC!wZ+D!#<D;IfH!t?3CfBO4fAO3!#<Z,J!x+&I!#<Z&eO3S1rfI!sc3DfCO4fBO3S1sQ1h!xI$!#<$'HfG!sV3BfAO4!{T%!#<>+!#8j$!t+$s!#8L/f!#:;2gf<!#:5<!#8;4!sb$!#:@+LfK!t^3FfEO4f!we$nO4Q1Ng00[hS1tfMQ1SfLfGO2fFf2!v8$fMfLfEf1!vE+N!vE&M!#:k&oO3fM!t23HfGO4fFO3Q!#:1$Q1tfOQ1SfNfIO2fHf4!t+%PfO!s3%g00ogS1ug010JS1vQ1vg010gS1w!v_$2g011GS1xQ1SfEQ1YfDO1O2fKO2O2Q!s=%KQ1YfJ!s=$EO2O2S1yQ1CfIfAfEfDg00@TS1zfBO1O5S1{f?O3Q!#JB%BQ1y!{D0{!s4$O2!sG-v!s%$w!yS$!tA'FQ1YfE!tA$L!tX-LQ1YfK!s=$F!s=%!t%-CfJfBfFfEQ1zfCO1!|f+!v~$S!v~&RfG!#>k&F!uE$3fR!w+3MfLO4fKO3!#>~1D!{~%!#>~,8f7O3S1|Q1afCfD!v@$4Q1|!yf5!ud3EfD!uM+HQ1YfG!uM$N!ud-NQ1YfM!s=$H!ud6MfE!}:%zfF!ud-ug011dS1}!sl$RfP!sv+PQ1YfO!xM,S1~Q1FfNfKO2S20fC!w~0~!t=/20!w~5!t/'Q!t/+QQ1YfP!w|/!#5--fOfL!s:+!wZ$X!wZ&W!sU$!wZ$KfJ!wZ$W!wZ3RfQO4fP!wZ4IfH!wZ2=f<O3S21Q1afH!{}$JO4Q21!wZ=!u@'S!u@+SQ1YfR!wX/!u@0RfO!s:+u!sc&UO2S2!sf'UQ1YfT!sf$PO2S23f1!v{/2!sw023!v{5!sy$V!tG2!t%$VQ1YfU!t%$Q!vm1]!vm&\fQ!vm'PfO!vm$\!vm3WfVO4fU!vm4NfM!vm2BfAO3S24Q1afMfNO2fOO4Q24!vm=!u2$X!u27YQ1YfX!u2$T!sF+!#<L$!up,!#Gq$!sC&Qf2f1O2!#:A$S25Q1Q!sF'!sU'!sG$!sU$S26!sO%Q26Q1Qf3f2!sa'g012B!s`%f1n20!u3'1!u4$000i2F1mpB012Fi2G1n!s1$GS27!to&!#>f%F!s+$GS28f0Q1Rf[f2!tu$!s2$O2Q27Q!sA%Sf]Q1Yf\O1O2S29fX!#<r$QQ29fXO2f[fHfYfXfWfVQ1zfUO1fTfCf>f9!#=k&=Q1!~;$VO!u,%U!vK&!#>1/f`!#=r'fUQ1zf4O1g012bS2:!sl+fZ!s@&O2S2;fY!w\&:Q1!{N$ZO1!s0&4O1Q1T!#YP$2S2<O2S2=Q1YfYO1O3g013MS2>!#AA&AQ1=O1Q1Y!st%O1!#AT$g0142!t/'Yf1!sI$f0O1O!#[r+0O3S2?g014O!w[%O3i2H1y!w<$Hi2I1x!s1$IS2@Q2;Q2=g0152S2A!#B`&=!yO':g015XS2B!tW$!s%%Sg0168S2CfZ!uW&g00PXS2D!tc&Z!uW%E!v6&Q2<g016[S2F!t'1z!sx':Q1Sf0!v;/G!to'Hg017@S2If4!vb'!t6+!w:&JO<OB!{d%Y!sE/Y!sE%KO<g017dS2L!xh0ZO1f4O2S2M!wz2!w},!t^'!t;+!wt+S2NQ!wr?2@Q2MQ1SQ2H!v0'1S2O!so,!w27Q!w,1Q2C!tv&Q2OQ!v[;2HQ2I!wP+Q2EO<!vI-J!v80KO<f3O4Q2Ng00:TS2Pf[O1!|o%Q1Yf[!vP%QQ!s?&!s0%e!sI/e!sI%RQ2Pf8!s?/8!uM%Pfa!s</a!sU%Sg00;9Q1UQ1VO2S2Tg00:8S2U!sM$UO!#G@%!sD$Q!s<&W!#3d&!#4M&V!sK'UO2S2WQ1jg00<=!s|%f1O3pB!#3r$J2Ha!yV$JS2XQ!sP$!sa'!s{/!sF$Y!wD,1mg00=AS2Zg00=mS2[g00>YS2\!{n%8KS2]!#hr$UB!s9%94!zp+^g00?kS2_!wd%g00A3S2`!sC%aO3Q!s@%2`O2S2bO3g00B;S2cO2Q1cQ2Z!yl%dQ1;!s3$g00CGS2e!t>%CeS2fQ1:f2O2S2gf1Q!s5%3O2S2hO4S2ig00DaS2j!z>$g00E?S2kg00EcS2l!s;'FNS2mg00FmS2nQ2ng00GMS2og00GmS2pQ!sQ&Q2mQ!sG$Q!sB$HQS2q!tX%N>S2r!u?$r!s7%LOS2s!uj$!t[$tg00I<S2u!s9$!~/,vO3S2wQ!sQ&2!s>+x!v$$b^S2y!sC%g00MYS2z!sH+{O4g00JFS2|O7g00JfS2}Q2nO1Q!u#9Q!tz$!to%Q2t!s/'xQ!tS%~O3Q2yQ2{O4Q2|O7O8g00OD!sp,oO2S30g00Off0f2Q2DQ1BQ1D!#;]&g00RLf0f!#@H&dg00S8!uN$Rf1O3O4S31i2K4__ffpB212Ki2L8__varmap!s8$Li2M5__wit!s5$Mi2N4__x1!zu$Ni2O4__x2!s4$Oi2P4__x!#\s$P!zn-!#4`&2Gf1O2!#;r$!s:&f1Q1Sf2!wH-32O2f3O3!{e-N!s+$O!s+$Pf0Q1Yfb!#9F$!#4|$fcO1f8O4i2Q7__arith!t|$Qi2R6__sat4!s6$Ri2S!s6%5!s6$Si2T5cstr3!s5$Ti2U!s5$2!s5$Ui2V!s5$1!s5$Vi2W!s5$!#dI$Wi2X4cstr!s4$Xi2Y3Hd!sA%YO4f2f1f0O5i2Z3HL!#PK$Zi2[3w''!s3$[i2\3o!s3&\i2]2Hd!s2$]!s+$2fOfNfMfLO?!#C]%d!#C]%cfX!#C]&WfVO2O3fcf\!#CF0!#?1'!#CK&fHQ1afT!s>&O2fVO4fH!#CB2g019RfVfUO2g00a@S3!#=A&VfUO3S34g00`@S35Q3!#8k$!sG+WfVO3S36Q35Q36O1!u'&g!u'&ff[!u''ZfY!u'$f!#Eb2af`O4f_!#Eb3XfW!#Eb1LfKO3S37Q1afWfXO2fYO4Q37!#Eb9=!si$3S38g01:5S39Q1=fY!#Ay&!#NL,Z!#E%$xQ29fcO2S3:O!#IA&c!z3&O2S3;f]O2S3<!#FZ1Cfbf1f^f]Q1zf[!#NJ,!#CO+f]f0!{D%!uk%!s?$!#ZU9ifhO4fg!#ZU/!#vq+d!#A},cO3!#8|/!#Zo7!wV$l!wV&kf`!wV'_f^!wV$kfd!y[5]O1f3!y[+PQ1af3!s>&O2f^O4fP!w;3!t8&m!t8&lfa!t8'`f_!t8$l!u`3gffO4fe!xh4^f4!xh2RfQO3S3=Q1af4f^O2f_O4Q3=!tS3i2^3IH!#yb$^!s+$Ci2_3HL!s9%_!s+$!#jW$3!xs3YfY!xd+\!#?S+3>fbO2S3?!sC+b!#>v+3@f\O2S3A!y%4afZf]f\!#AV%!y%7\!y%$\!y%GhfgO4ffO3S3B!y+8c!y+-b!y+Lk!wr&j!wg$!wr$^f]!wr$jfc!y+5\O1f\!y++OQ1a!uW%\!y+$]O4fO!}A41Q2`Q!#KS-]!#?H$3Cf]!#FS/Yf]O1Q1RO2S3D!s5&O3!#FBB3CQ3D!#F&I!#NQ$]!#HP-!{6$S3EQ2`Q1R!s>'RO2OB!sT,3EO<Q2P!tn%!#Df&]!#D|&f!s</fO!#E:,2SQ2TQ2VQ2XQ!#CM%!#A~$!#Ay&!#AZ%!tQ$FQ!#AP%!#>rJu!ty'S3G!#>o%t!#>o%Q30Q3!#:[$K!#=c$!#=Z$!#=R$!vk'!#LB&RO2f0O!#j2$N!#<S$cO1O1!#<8&`!#<$$!#;b$`i2a!s6%!#<%$a!#;i$!#;`$!#;X$O4fffe!vj$!{5:ffeO4fdO3Q2`O3O2O5!{2,ff`!{2+ef_!#Xf-:fgfa!sC+!sO&!{/$n!{/&mfb!{/'af`O2O3S3HfmQ3B!#3h1_f_!#3h1SfRO3S3IQ1a!sD%f`O4Q3I!#9R9:fifcO3g00^>S3JQ1:fd!ss$tfqQ1Sfp!~;$jfV!#ly+!#3n&cfc!#3Q'fQ!#Kx'3Kf1!#a4,1Q1Yfk!|g$f!#\q,QQ1Rf2O2S3L!#kh%3Q1Yfm!sO$iO2!#3h/g!tS$g!#3hF8frO4fq!#9k9n!#3e,m!#3eF!sR$ofi!wh+w!wh&vfkO2S3M!wk%jfiO2O3fv!t]36fpO4foO!#8h2hfh!w~2\f[O3S3NQ1a!sD%fiO4Q3N!w~3!tn-Ci2b2H1!s2$bi2c2H!s>%c!#8l$i2d2H!s2%!#Bx$1Q1tfpQ1SfofdO2S3OfifU!xG5bfb!x,+eQ1Yfd!w\$e!xD-!s=$j!s=/!xD,fO!#q'&gQ1Yfl!sL$h!xA2f!xA$f!xAGlfqO4fp!xA:m!xA-l!xALnfhO3Q3JQ1=fi!tN$tfwQ3Mf0f\O4!u5&lQ!#[>$O2fmO2!vD3jfj!v,+m!u_+S3Pfm!vG-!s@$2!sj'!vG+!v$-l!v$$l!v$Grf7O4fv!v$:s!v$-r!#<&K{!{7&zfo!#3y&n!ty$3S3Qfz!tQ3of4O4!t9%!{70lfl!{72`f_O3S3RQ1a!sD%fmO4S3SQ3R!{:612C!zt%!{4%!zt-0Q1tfvQ1SfufjO2fif[!wh+k!zE,l!wh5i!#3O$x!x:+k!sP'S3TO2Q3T!wV7k!wV$k!wVGq!~<$u!wV:r!wV-q!wVF3J!u4$!#Rb$@Q!wD9n!wD%S3U!wG-f0Q!vv:012>!{M%Q2`!uD$!t#&3U!ws&3Rf0fmO4!sT&Gg01:QS3V!t,$_Q1zfkO1!#5C$Wg01:mS3XQ!#@0%!#ic'_!#d+$S3YQ3XO3g01;MS3Zf1!#81$[!u^%Q3Zf0!#i\$!s]'2!#>s$\!s]$!sL%S3]Q3[!sI,3!sj%^!sI-g01;e!#i|%0!#i|6!uA$H!s+$IS3_!t~&3]!w0$H!s+$IS3`f0Q1zflO1flQ2:Q3Zfl!s7&!#^[%!~3$!#C\%!s0$!#U;+aO2!#CZ+3ZQ1YQ2Ug01<HS3b!z,%l!#C$-!~|&c!t/&Q3a!#bGA!si+3cO<!#C?$l!#C%-!sw&dQ2Pfo!s?/o!s?%e!#C;B!#C1Ktg00M2S3fQ2w!#BxK2Uf0Q2G!{\$!#Bn'q!#Bn+!#Bd$!#BZ,!#BT'O3i2e1H!s5$e!#:<'3XQ3W!#7Z%!zX'!x$$O2!|?&1[f|!#4{%{fpO2S3g!#4~$ofn!#4~$hf{ft!|F1!#Iy$`Q1afmQ1z!#?g%nO4f`!|\9f?Q3Xf0O6!|Y'fsf_O4g01<jS3iQ1tQ3hQ3g!}b%!sK$!tE$f`O4g00^\f|!sD&!x#'!wp6:Q1mQ2ZQ2[Q2\!vl$!#cs%Q1zQ2`O1O1S3jO2S3k!sG'aQ2bO3O3Q!#co13l!#Ht+e!sP$gf1g00DCS3m!u|$O4S3n!xy,k!xy9!y8?3Gg00I_S3oQ2x!y8&S3pQ!#at'!szXQ3o!#J%+S3qQ!#bkG!s^&!#J}'xO3S3r!sl+sO8O8!z|A!s+$OS3t!wQ'Q!#bM$2S3uQ3u!|w'Sf2f3O2S3vO2S3w!#7q'!#a&1S3xf0ftp+01@fifkO4!{f:X!x~A!s%$!x;5!s+%fQ1:f4O2S3yf2Q!xF-zf1Q2hO4!xM`!#fU+{O3S3{!w#$!#h,$!tB$|!v|+}!xa`!w{+3|O3S3~Q3og00Kl!s<$!#P5$UO2Q17O3S40!#48&!#hqM3r!u9%41Q3oQ!si+S42!y+K!s+$Pi2f4__x!~p%f!wh0!#?~$!#;>$43!y7$4!#@<&!#u\$45Q!$TJ'SQ3v!#[j$WO2S46!y[;!s+$P!s+$fS47f0fuQ1YfsO1!yp'hfjO6!yp;O6f0!z6&^!#6U$!#6-%z!#6-%yfn!#D'&mflO2O3fy!#?b2nfmO4!#@c$!#Cl,_f^O3Q2`flO4O4eg01=ES48fkfkO2g01=efkO1O6Q1_!s:+>J!s:%!v]$C!s+$!#]a$b!s+$dfof0f5f2f4f1O:!s:$e!sR-!sL%c!s^-dfjf0fPf7f>f<f5O!$J&$!#>`%!#>^/!s/&i2g1!v:%g!sQ$^!t,-_!t#%fXf0fCfBfTf3O:i2h1!tR%hf0O1Q35Q38O1g01>oS49!#_`'XO2Q3?O2S4:Q3AfC!$[r$CS4;!#:e%4:!#_F-3A!s4$O2Q!sG+!#fG&YO2Q!#f=$!sU-<!s4%4;!yh&^Q!#[B'4<fd!yl'fdQ!#XK%2S4=f^O2O2!$6y/wf[fZ!#GB$!s^%!t6'49Q1wf\f[O2S4>!#Gb%_Q1Yf^!#OS&S4?f0!tS&!uI%>!tr/4?!uI5wf]!#_V$!$/o2`Q1Yf_O!#Us%!uS2aQ1Yf!#w}$4@fgO!#Pd/f!s[$a!uP1w!#a,$!#IJ+!#Ez-w!$0_/AQ1=f2!#zj$1000S4AQ2?!sR,!$0\,4B!#F=%4B!s^&3f2!#Ea,?K!$0_>!yK$F!s+$!$b|$=Q4A!~$$!$0R%f0f`f_f!$,,+`f_O3Q2LQ35!s8&af`O3S4C!z7%1!#^2$Y!#~>$!vA%3S4DO1S4Eg01?nS4FQ4CQ4D!#bTA!w%%aO!#E},!#g5$4G!wa%`!sA/!wQ&HO<O3f8O4S4IQ4EQ!$'s&fbfaO3S4J!to,!#u:%a!to%K!t\Cb!sZ'!tA+b!xT%!tt'4GO<S4Lf1O4Q4KQ2Pfc!#Fw-!{W&M!s?'!s0%m!sI/m!sI%NQ2Pfh!s?/h!s?%O!#<i-p-!$O;$:Q!#~l+!#<f0!#B/&!#<b,!s22!sI%!s8&f2Q3FO4!#<}bs!s+$zQ!#}Q&1O2Q!#}k&Q15O2!#:v'P!#<~Ag00b:S4Q!t<84PO6!sf'g01@WS4R!sO7f4O6!#<-Ji2i4__p!#|l$i!w#,!xt$f0f!y?$S!s5&1!#|W$k!|x%f4!#;d?if0!#3A%3Pfs!#33'sQ1YfrO!#Yv,Yfi!zU%jO1f7f8O5!#;},!#8c$R!s+$U!s+$!#g9/!s+$Zi2j4Hjk!#{r$j!s+$E!#<E$!#91%0O1!#3P&xQ!#4j&DO3!$;]'3;fi!~P%Q!s2$O2Q!|[&P!|C%!zU'!#wW$4T!s?'!s0%lO1Q!#O_$g!sS/g!sS%U!{&91!#k}5i!#Im`rQ3o!$'e+S4V!yE,0WHS4W!yn9VQ!y_:5O6S4XO7!#BjN!y`4!#Bb&0!$'1%2Q4;Q44f4!#Yw/!#B74if0!s`&rQ!#Qa%2flO2!s5%kO1fl!yCV!y5:!#8x,211000!s'$!sR'!y[6=f^!y[4Kf`!y[+Kf`O2!#9'/^f]O3S4Y!#9'1^!{c%]!#7:$ZO1S4[Q4FQ4YQ4Z!#7HB^!sh'!#7H'!#>U$!#si/O3f5O4Q4[Q2Pf_!z_/_!z_%\!s?'!s0%i!sI/i!#4|$Pfd!s</d!s<%!{=K!#7C-hf3!#77,1Q2g!#L|h{Q3|O3!#QZ04]!#6n'!{b;XQ4]!{Gg43f0!{A$f4!xn$v!#q'$!{HJi!#;9'fo!#5j$nO1fofi!{H~!{H-!#7O&>!#n#$QQ!$#e$O2g00UcfiQ1SfhfcO2S4^fbfN!s6%]O2S4_Q1]!#Ev&`fI!{X0ZfYO3S4a!{X2!y1$!$D<&4bO1S4c!{X$aQ4b!{XC!$C5,!$B}0O3f1O4S4dQ4cQ!$Bd/!$Bn0!$B_$`!{4/!#B#%!#U=6!#U7,!#Z2D!#Xa-!sH:!#Yz+!#XHL!y{,1R!y{$3LQ!#X-<f0fkfpf\f?!#X$/!yPHQ!v\N4!#XdS!#BS,y!~Y%hO4S4f!~\gt!$AV+!#Bd,S4g!~q%!#VY,h!#^D`{!su$g!su+i!#3h+!#W[Q!s+$!#WS60!$58$!#W:%!#W7%!#W2Hf0!#~8$jO1!xt$[f=!#W+/!xt~!xt$3tQ3xf0fefpfZf\!z@V!#xQ$\!~b$Q!$Pc$fif^O2S4jQ!$T^%2S4k!$KW%012G!ztu!zRE!xf-!sH;h!y0c47!x='dO1!vq$Yf[!x=Ug008cQ19Q4`O2S4lg00d<!#7Y&mO6!w9/!#UB&!w<%dO2S4nQ!#O0&Q4j!zQ%4kQ4n!#:|$!wFn1!#>w:!#dc$!#e/,5O2!#?'-!#>~D!#>;9!#c$F|!#OE+!%7B+4oO2S4p!#?U%!#k$&Q3}!#d,,!tBW!#d6$3~!#dy'!toF~Q!tW'!#jt'!#@^Ufi2k4__x!%'&$k!w_3!#[J'3f4O!#Z%$44!#\A%!yF$!#e1$Q45!#OO&Q45f5O2Q43!#A=C!%3Q$k!#t@$!{Q$!#4q-8!#4oVlQ4mO6O<Q1tQ1[fiQ1\Q4_O1Q4`O3Q!#@S$O4g01A;!#_`$g01A`S4qg01BDS4r!#_v%3ZfZf[O2Q1_!s8%O3Q1_!|K%Q1BQ4qQ4r!#_3%3Zf\!#^+$@Q!$8'4f1!#}v&IQ1af^!$7p>1Q4r!#^x%!#~6-_O1!#5_$sQ1D!#_523Y!#`<%r!#}Z%4t!#^d&r!$hh/3\!sO$!#_L&uQ4t!s@'^!s@-g01B^!#}iC!#_-1u!x8$!#_-'Q1zf`O1f_Q2:Q4r!s5+!y:+!#]h%!#}\+4vQ!#K]&!#D7+4rQ1YQ1Qg01CAS4w!sn&Q4v!#}HA!#^q'4HO<S4x!#dg$_O!#ME,!#Lp%yO<Q2LQ4r!$J2$!tm$!tj&!sJ+z!t`5Q4w!t3/!t-,4yO<!#^T$z!#VG0!#V8@!#V%0Q!#5k8!#E^D!#\-9!$#;AQ2y!#4z+!#\X+!#BtXt!#5p0!#rrHw!s[0!#GEQ4S!#]0'!$qC$2!#Av%2f3!$d>0!#GT0Q!#N8$Q!#RJ$f7f8!#@DTi2l2H!$E^$lO4O3!s0'!#V-&DQ4s!$%a1!{o&S4{Q!$%d'pQ1\Q3OO1Q1]fcfbO2O3S4|fofhQ!$%[5TQ1af`Q1z!#gK&}fbO4fT!$%^8S4~f:Q1D!$%a&1[fo!#st%nfc!#st&bfa!tD$50fnfg!t7&SQ1af!u+'O2fa!#<b$!$MR'zQ4}O1S51!t_$faO2S5!sk$!$M]+g01CcS54Q1Rg01D@S55!|p+!~f$a!~f056O2O2S57!s:/8Q!sf$Q!sa-!#j>%O2S59!$NRD51Q58!#3:@Q4}Q57!$Nv848Q!$Nv+!s8$!t^'!$s2%2!#5j-S5:g01D]S5;!#3&-!wu&Q56!#4kA!#k'/OBO<Q52Q59!tiE5:Q!tA1!sq0B!#5@'af`!#5@'!#nx,2S5<!#5@8!sm-!#6Y0f2O4Q5<!#UR%4J!#UF$4KO1S5=Q4FQ4JQ4KQ4LO3f9O4Q5=Q!#m$/!#m20!#l{+4Og01EDS5>!xe,f!tx%!#e1$5?!#?j%N!$oa%!s7$!z2%!wb&?O2S5@Q5?!$No'QQ5?Q1R!sO,@Q1RO3O2O2!yw0g!t8%h!yw%!sP$!tV-h!zx+i!zx/O2S5A!tc3A!tc3AO2S5BQ5A!tc/A!tc0B!tc9i!tE+j!tE1!tp%!#_x0!#]:0!$42?1zQ3jO1S5CO1O1S5DO2S5E!sO&!$4C+]!s+$^!sa&5CO2S5FO3Q2bO3S5G!$4^,!t9:5D!#=r$!su15EO3!s:&5F!$5N%S5H!ss45H!t+85EQ5G!$6$3!s$%!#W0A!s6&yf4!#Jn-f!#c:3!sE-!sQ1!#KAXg01EfS5I!sY9!#kS86O6!#=YEg01FJS5J!s7$!#Xa&4!$?%$5K!#X}&!#LA'!$~G$5LQ2v!w;%M!#Jb'Q!tm:!tR@5MQ3oQ3G!#L0HtQ2y!sS,!tC$!#S\B!#Ml8!tyW3GQ3fQ!vH%5KQ5LO3S5N!u/IxQ2yQ!sS+!vJ[N!vJ1!xf:7O6!v8H!#C{U5L!u>$K!#C{h5LQ3o!st,!#C{K!#EN/8!s$%!#QuR!s+$ii2m4__p!#<v$m!#5X54;Q1Nf!#Bv$:f0Q55f3Q32O2S5O!#72-O!#72,!$bi$!#71$!#7}/5f4f3O2S5P!sQ+2Q5P!sn/P!$cL$6!#7F$!sI$4f5!#|3,Q1Qf5f6!#8F'1Sf4!#7}+f5!$yl,!s+5!#SS<i!s+$m!$aJ'5!u9$!u/+Q!$&X$!#9@%n!#9@4!sE&!#nE$5f3f4f6f;f<O:!#GA,Si2n!$eI$!#TP$ni2o2z!#Gc$oi2p2H!s2%pi2q2z!#G;$qi2r2H!s2%!$zG$!#o,@lO4Q53Q3!%94$zQ1afaQ1z!#|v%5QO1S5R!sB$@Q1[fr!#FP%qff!#FP&efdO2O3fq!$\u4kO4fj!$;F1WfVO3f0fd!$SH+Q!$I|$1[fq!t,&pfe!t,'dfc!#GW$S!s?%k!$e4+@Q5Sfpf!%au%fUQ5QfcO4O4f7!%M7&5Sfp!tf3kfjO4!$c$$!tf-VfUO3Q5R!sh%e!v#$fbO2f0!#Xn%l!s+$^!s2'012e!$:x$Zf]f^!#VI'4sQ3XQ3_Q!$S4&!#TO'3Z!#IZ,!$S4%_O1Q4v!$Rx6Q3b!#RM-!#TB,4x!#E9$3Zf_!#{K$!sq+!#E9+T!sxD!#E911O4Q5T!#SS~!#SS9!#RFCf!#RFS!s[%!#`t&!#RDO2U!$Yh%2Uf1Q3!#_A7!#R2$i!#F='f8!#QH%!#y:R!#R&63X!#R&-4{Q4~f:!$SH,!#PG$fSO4!|E&4|Q1Sfo!$`y%U!{^%!#R3$fTO4f!$FI2!zz-n2002!%l0$!#zT0i2s2b!#zZ$s!s+$>i2t3Hc'!s3$!%27$]i2u3Hj!%h9$uf0O1i2v1sn200112v!sw%12h1112G!sX$v!tT-b!s+$e!s+$c!s2'!$F&+!$E`<!sR$Di2w3HW!%/r$!%j<$D!sYC!sL$!$F&&!sRAEi2x3Hf!t,%!%E#$d!sY?012;i2y3vs!sY%yi2z2v!s2%z!s_&!%lP%1!%lP2!sK$?!s+$@!s+$A!s+$B!s+$!$H/$!u1%!%k|Si2{2I!$`b${i2|2L!t_%|!s+$!u+%1!tk%i2}1p!x#&}01!to+!%F%$gf0O!t3%:i2~2S!wi%~i303mempB0130o").
Qed.

Lemma fields_write_field : forall mem Sb L vs size k o w v,
  fields mem Sb L vs -> nth_error L k = Some (o, w) ->
  layout_others_disjoint L k o w 0 = true -> layout_within L size = true ->
  0 <= Sb -> Sb + size <= 2 ^ 64 ->
  fields (wbytes mem (zw (Sb + o)) (Z_to_le_bytes w v)) Sb L (list_upd vs k v).
Proof.
  intros mem Sb L vs size k o w v Hf Hk HL HW HS HSz.
  assert (Hin : 0 <= o /\ o + Z.of_nat w <= size).
  { clear -Hk HW. revert k Hk. induction L as [|[o' w'] L' IH]; intros k Hk; [destruct k; discriminate|].
    cbn [layout_within] in HW. apply andb_prop in HW as [HW HW']. apply andb_prop in HW as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    destruct k as [|k]; cbn in Hk; [injection Hk as <- <-; lia | exact (IH HW' k Hk)]. }
  pose proof (fields_write_field_aux mem Sb L vs size o w v 0 k Hf HL HW) as H.
  cbn [Nat.leb] in H. rewrite Nat.sub_0_r in H. apply H; try lia.
  intros d Hd o' w' Hd'. cbn in Hd. subst d. rewrite Hk in Hd'. injection Hd' as <- <-. auto.
Qed.

Lemma fields_agree_field_aux : forall F mem mem' Sb L vs size (o : Z) (w : nat) v (j k : nat),
  fields mem Sb L vs ->
  layout_others_disjoint L k o w j = true ->
  layout_within L size = true ->
  (forall d, (j + d)%nat = k -> forall o' w', nth_error L d = Some (o', w') -> o' = o /\ w' = w) ->
  agree_out F mem mem' ->
  (forall x, in_franges F x -> Sb <= x < Sb + size -> Sb + o <= x < Sb + o + Z.of_nat w) ->
  cell mem' (Sb + o) w v ->
  0 <= Sb -> Sb + size <= 2 ^ 64 ->
  fields mem' Sb L (if Nat.leb j k then list_upd vs (k - j) v else vs).
Proof.
  ltac2:(KReplay.run1z (kr_t_MemRel ()) [] "#&->p%1p%2p%3p%4p%5p'2p'3g01Fmg0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;S18Q10Q11Q!sG'pB1!t1$9Q19g002]S1:g003ZS1;g00eVS1<Q!s9%;S1=O2S1>O1S1?g00f6Q1>Q1?Q1;Q1:O1Q1:!s%$=!s+'=g00fXS1@f;f9f7f6O4g00R2S1Ag00Q2S1Bg00h3S1Cf8f1f5f4f2O5g00QRS1DO3S1EQ1AQ!sM$i^S1Ff9f7O2Q!sB%G!t3$A!t6%k@S1Hf5f0O2f4O3S1I!tT'AQ18Q!u+%Jg00kWS1KQ1>f>f3O3g00l5Q1>g00lWS1L!s[%f1f0O4O2S1M!sI$9]S1N!sp$:f2f<O3!tE%f1f;O3O2S1O!vf%i202w'pB1120i212o!s2%!w+&i221d!s7$2S1Pg01H@S1Qf@f?f>O3!w+$1IUS1RfBf0O2Q1Ng005TS1Sf@f1O2g00:8S1Tf1g006nS1Uf@f<O2S1VO2!sV$Q1SQ1UfA!s<%Wf!s<$Tf2Q1UQ1Wg0060S1Xf;O1O2O2O2!tf%!tl'31x!tl$3g00[hS1Yf@Q1Uf?f:O2f9f8O4Q1Sg006PS1Zf@O2!t=+=!tk$7hg008ES1[!zU$!zM&\Q1[Q!zE%]O2S1^O2Q1@fCfBf@Q1B!yS'g00m7S1_f:f9!st$mWS1`Q1:f?g00o4S1af9!tX$;O4f?n010!s#$2!|1%bO4!uC/!s+Mi241k!um$4i251j!s1$5i261v!s1$6i271w!s1$7i281o!s1$8i294size!s4$9i2:2vs!s2$:i2;1LpB012;!|#=Q1@f:f8g00BgS1c!z]&df6O4!{W%Q1CQ1d!{z,!{Y$!sA'FQ1d!{n+!st$!{S/JQ!{F$Q1df3O3Q1MO3Q!z_'!zY%!zS/!zN%Q1Qf?f>f=!zF$Q1RfA!zA&Q1Sf?f1!y_%1!x~%<!yT%!z/'V!y~1VQ!yy;!yt%Q1Yf?Q1Uf>!yo0Q1Zf?!yj+@f=O2Q!yC%;!ta$@fDfBQ1df0O4!s4%CQ1d!yX-Q1_f<f;O2S1eQ!yQ%1Q1af;!{t%ff=O4f1!yO3gO4i2<2Hf!tk$<f?!z[%A!t&$c!t#$O4Q1_f;f:O2S1h!t@$!tC&p-0!tO-f0!sX'!s-'!t;1g00;aS1ig00cES1ji2=1zi2>1ln10112:!sO%2012=12>f0g00oKS1kQ1ki2?1bn0112?!su'pB212!t}&B!v%3h!ux%!t_,af:f;O2f<O4!tl9O4e!zt$<!s]$!sn'@fGfEQ1dg00<aS1l!vt$f0O3S1mO4Q1jQ1@fHfG!wQ5@!x<%!tT%!s^$3f2O3S1nQ1af?f@O2fAO4Q1n!wY3oO4f0!s;+0!td%!s+$:!s+$!#7E$2!vS%>!s^$121!vS&8O1i2@3HSz!sR$@i2A2HS!s2$Ai2B2Hc!s2$Bi2C2HF!s2$Ci2D3Hag!s3$Di2E2Hk!s2$Ei2F2HW!s2$Fi2G2H!~7%G!ta-4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!}E$<!}Z'?!~vA=f;!#;r$Q1EQ1GQ1PQ1QfBfAf@!}T+D!}T-B!}T0B!}T3UfC!{g%p!}]1p!}]FB!#8,$!}]3B!}]+C!}]-@fEfDf@Q!#72\!#7,$!#7$$!#6{$!#6v$!#6q$!#6i$!#6c$!v`A>f<!z1$>!u+$3!#6T1!s?$:f9O3!#6]<!sJ$;f:O3!#6fE!sS$@f?O3!#6oPCfBfA!xA+E!xA-C!xA-p!x;1D!x;%q!x;1q!x;FC!y5%!x;3C!x;+D!x;0FfE!uQ&!tt&!xE~!xE'!sV->f0!|>J@f>!|>6EfDfC!v{+G!v{-E!|>0E!|>5F!w%%r!w%1r!w%FE!ve%!w%3E!w%+F!w%0HfG!|>~!|>MAf?!xY%Q!#G#':f9O4!|K:!sL,;f:O4!|XE!sW,<f;O4!|eN!s`,Af@O4!|rUFfEfD!xu+H!xu-F!xu-r!xo1G!xo%s!xo1s!xoFF!yi%!xo3F!xo+G!#@f5KfI!ud3DfCO4fBO3!#@|&KfJ!sJ3EfDO4fCO3S1tQ1g!y[$!#@P'JfH!sV3CfBO4!~%%!#@f+j!t'+t!#=V/e!#>~2ff=!#>x<!#=E4!sb$!#?'+NfL!t]3GfFO4fEO3Q!#?0$NQ1YfOQ1UfMfHO2fGf2!uq%OfM!ws$!s3&N!so3IfHO4fGO3Q!#>x$Q1YfQQ1UfOfJO2fIf4!sa%RfP!s3%g00ogS1ug010JS1vQ1vg010gS1w!vC$2g011GS1x!}h$Q1XfEO1O2fL!y<%!s=$LQ1XfK!s=$FO2O2S1yQ1CfJfBfFfEg00@TS1zfCO1O5S1{!#=Q$N!{~'y!|40{!s4$!z?&!s9%v!s%$w!xv$!tA'GQ1XfF!tA$M!tX-MQ1XfL!s=$G!s=%!t%-CfKfCfGfFQ1zfDO1!}V+@fTfS!vh3NfMO4fLO3!#CQ1EfDO!#CQ08f7O3S1|Q1afDfE!u|$4Q1|!y/5!uH3F!#5d$!u1$IQ1XfH!u1$O!uH-OQ1XfN!s=$I!uH6NfFfJfIQ1zfG!uH-ug011dS1}!sl$ZfQ!sv+QQ1XfP!x1,S1~Q1FfOfLO2S20!~~%!wA+~!t=/20!wb5!t/'R!t/+RQ1XfQ!w`/!#5Z-fPfM!s:+@fYfX!w>3SfRO4fQ!w>4JfI!w>2=f<O3S21Q1afI!{E$KO4Q21!w>=!t|'T!t|+TQ1XfS!w</!t|0SfP!s:+u!sc&VO2S2!sf'VQ1XfU!sf$QO2S23f1!v_/2!sw023!v_5!sy$W!tG2!t%$WQ1XfV!t%$R!vQ-^f]!vQ3XfWO4fV!vQ4OfN!vQ2BfAO3S24Q1afNfOO2fPO4Q24!vQ=!tn$Y!tn7ZQ1XfY!tn$U!sF+!#<@$!uT,!#Kd$!sC&Sf2f1!#8|&S25Q1S!sF'!sU'!sG$!sU$S26!sO%Q26Q1Sf3f!#9_'g012B!s`%f1n20!u3'1!u4$000i2H1mpB012Hi2I1n!s1$IS27!to&!#>`%H!s+$IS28f0Q1Zf\f2!tu$!s2$O2Q27Q!sA%Uf^Q1Xf]O1O2S29fY!#<f$SQ29fYO2f\fHfZfYfXfWQ1zfVO1fUfCf>f9!#=_&=Q1HQ1zfWO!u,%V!vK&!#=}/fa!#=f'fVQ1zf4O1g012bS2:!sl+f[!s@&O2S2;fZ!w\&:Q1UQ1Xf[O1!s0&4O1Q1[!#\i$2S2<O2S2=Q1XfZO1O3g013MS2>!#A5&AQ1=O1Q1X!st%O1!#AH$g0142!t/'Xf1!sI$f0O1O!#a,+0O3S2?g014O!w[%O3i2J1y!w<$J!s+$3S2@Q2;Q2=g0152S2A!#BO&=!yJ':g015XS2B!tR$!s%%Ug0168S2Cf[!uR&g00PXS2D!t^&[!uR%E!v1&Q2<g016[S2F!t'1z!sx':Q1Uf0!v6/G!to'Hg017@S2If4!v]'!t6+!w5&JO<OB!{_%Z!sE/Z!sE%KO<g017dS2L!xc0[O1f4O2S2M!wu2!wx,!t^'!t;+!wo+S2NQ!wm?2@Q2MQ1UQ2H!v0'1S2O!so,!w27Q!w,1Q2C!tv&Q2OQ!v[;2HQ2I!wP+Q2EO<!vI-J!v80KO<f3O4Q2Ng00:TS2Pf\O1!|j%Q1Xf\!vP%QQ!s?&!s0%f!sI/f!sI%RQ2Pf8!s?/8O!#f~$;9Q1\Q1]O2S2SQ1T!sE$\O2!sP']O2!s<'^!#Ez0S2T!sK'\O2S2UQ1ig00<=!sw%f1O3pB!#3O$K2Ha!y8$KS2VQ!sP$!sa'!s{/!sF$W!v~,1lg00=AS2Xg00=mS2Yg00>YS2Z!{P%8KS2[!#mb$UB!s9%94!zR+\g00?kS2]!wF%g00A3S2^!sC%_O3Q!s@%2^O2S2`O3g00B;S2aO2Q1cQ2X!yN%bQ1;!s3$g00CGS2c!t>%CeS2dQ1:f2O2S2ef1Q!s5%3O2S2fO4S2gg00DaS2h!yx$g00E?S2ig00EcS2j!s;'FNS2kg00FmS2lQ2lg00GMS2mg00GmS2nQ!sQ&Q2kQ!sG$Q!sB$HQS2o!tX%N>S2p!u?$p!s7%LOS2q!uj$!t[$rg00I<S2s!s9$!}i,tO3S2uQ!sQ&2!s>+v!v$$b^S2w!sC%g00MYS2x!sH+yO4g00JFS2zO7g00JfS2{Q2lO1Q!u#9Q!tz$!to%Q2r!s/'vQ!tS%|O3Q2wQ2yO4Q2zO7O8g00OD!sp,mO2S2}g00Off0f2Q2DQ1BQ1D!#;:&g00RLf0f!#?a&dg00S8!uN$Zf1O3O4S2~i2L4__ffpB212Li2M8__varmap!s8$Mi2N5__wit!s5$Ni2O4__x1!zu$Oi2P4__x2!s4$Pi2Q4__x3!s4$Q!zn-!#4B&2Gf1O2!#;O$!s:&!#Ur$2!wH-30O2f3O3!{e-O!s+$P!s+$Qf0Q1Xfb!#8{$<!s,%cO1f7O4i2R7__arith!t|$Ri2S6__sat3!s6$Si2T!s6%4!s6$Ti2U5cstr2!s5$Ui2V!s5$1!s5$Vi2W!s5$!#g#$Wi2X4cstr!s4$Xi2Y3Hd!sA%YO4f2f1f0O5i2Z3HL!#NZ$Zi2[3w''!s3$[i2\3o!s3&\i2]2Hd!s2$]!s+$2fPfOfNfMfLO@Q1@fefdf]!#BR0!#>='!#BW&fHQ1afU!s>&O2fWO4fH!#BN2g019RfWfVO2g00a@S31!#<M%WfVO3S32g00`@S33Q32O1O2Q!sG+XfWO3S34Q33Q34O1Q1@fhfg!#DR2bfaO4f`!#DR3YfX!#DR1LfKO3S35Q1afXfYO2fZO4Q35!#DR9=!si$3S36g01:5S37Q1=fZ!#@i&!#L\,[!#Cq$xQ29fdO2S38O!#Gm&d!y8&O2S39f^O2S3:!#EJ1Cfcf1f_f^Q1zf\!#LZ,!#B?+f^f!zW&!uk%!s?$!#Y99jfiO4fh!#Y9/!#zt+e!#@m,dO3!#87/!#YS7@fmflfe!x{5^O1f3!x{+PQ1af3!s>&O2f_O4fP!vw3Q1@fnfm!u$3hfgO4ff!x04_f4!x02RfQO3S3;Q1af4f_O2f`O4Q3;!t73i2^3IH!#},$^!s+$Ei2_3HL!s9%_!s+$!#AV$4!x;3ZfZ!x++]!#=h+3<fcO2S3=!sC+c!~i&O2S3>f]O2S3?!xI4bf[!#LG$zf[!xI9]!xI$]!xIGifhO4fgO3S3@!xL8d!xL-c!xLIlfkfd!xL5]O1f]!xL+OQ1a!u;%]!xL$^O4fO!|E41Q2^Q!#IG-^!#=_$3Af^!#DL/Xf^O1Q1ZO2S3B!s5&O3!#D;B3AQ3B!#C{I!#LE$^!#FI-!#?K$3CQ2^Q1Z!s>'ZO2OB!sT,3CO<Q2P!tn%!#Bu&!s`$Q2Pfg!s</g!s<%SQ2TQ2VQ!#AZ%!#@3$!#@-&!#?g%!tG$DQ!#?]%!#=#Js!to'S3E!#<|%r!#<|%Q2}Q2~!#;|$!#;p$!#;g$!#;_$!va'!#J1&ZO2f0O3!#:l$!#:`$c!$24$!#:E$`!#:5$!#9~$`!#:K$!#9l$!#9d$O4fgff!vP$!zW:gffO4feO3Q2^O3O2O5!zT,gfa!zT+ff`!#U|-:fhfb!sC+!sO&@fofnQ3@!~k2`f`!~k2SfRO3S3FQ1a!sD%faO4Q3F!#7u9:fjfdO3g00^>S3GQ1:fe!ss$YfsQ1Ufq!}>$kfVO!~q4dfd!~T+g!#I8+3Hf1!#]g,1Q1Xfl!|-$g!#Yh,SQ1Zf2O2S3I!#gD%3Q1Xfn!sO$jO2!~k0h!tS$h!~kG8fsO4fr!#869o!~h-n!~hG!sR$pfj!wI%xfw!t>36fqO4fpO!#7L2ifi!w_2\f[O3S3JQ1a!sD%fjO4Q3J!w_3!tO-Ei2a2H1!s2$ai2b2H!s>%b!#7P$i2c3Hc!s9%!#}p$1Q1YfrQ1UfpfeO2fjfU!w~5cfc!wd+fQ1Xfe!w;$f!w{-!s=$k!s=/!w{,gO!#l>&hQ1Xfm!sL$i!wx2g!wx$g!wxGmfrO4fq!wx:n!wx-m!wxLofiO3Q3GQ1=fj!tN$YfyQ1UfwflO2f0f\!#n]%UfmQ!#X6$O2fnO2!vJ3kfk!v3+n!ue+S3Kfn!vM-!s@$2!sj'!vM+!v--m!v-$m!v-Gsf7O4fw!v-:t!v--s!#:jH|f{!t23pf4O4!sr%!zt0mfm!zt2`f_O3S3LQ1a!sD%fnO4S3MQ3L!zw612E!zY%!zq%!zX-0Q1Yf!vK$vfk!zX$[!wI+l!z+,m!wI5j!~m%x!ws+l!sP'S3NO2Q!s'$!w74l!w7$l!w7Gr!}y$v!w7:s!w7-r!w7F3G!u4$!#O^$!wC:o!wC%S3O!wF-f0Q!vu:012?!{3%Q2^!uC$!s~%3O!wq&3Lf0fnO4!sS&Ig01:QS3P!t+$_Q1zflO1flO2S3Qg01:mS3RQ!#>k%!#f:'_!#`[$S3SQ3RO3g01;MS3Tf1!#7M$U!u\%Q3Tf0!#f3$!s]'2!#=`$V!s]$!sL%S3WQ3U!sI,3!sj%X!sI-g01;e!#fS%0!#fS6!uA$!#b,&3Y!t~&3W!w-$J!s+$3S3Zf0Q1zfmO1fmQ2:Q3Tfm!s7&O!#[U$!}j$!#B?%!s0$!#R5+[O2!#B=+3TQ1XQ1Tg01<HS3\!z'%m!#Ac-!~[&]!t/&Q3[!#^{A!si+3]O<!#Az$m!#Ad-!sw&^Q2Pfp!s?/p!#A}F!#AsKrg00M2S3_Q2u!#AbLTf0Q2G!{W$!#AX'r!#AX+!#AN<O3i2d1H!s5$d!#9v'3RQ3Q!#7<%!zU'!w}$O2!|:&}f|fu!{x1!#H7$`Q1afnQ1z!#>^%oO4f`!|69f?Q3Rf0O6!|3&ftf_O4g01<jS3`Q1Yf}Q1Uf|fqO2!}@%!tH+f`O4fff!sq$212^!u6%Q1@f{fz!}{3ofnO4!~{%!#6+,_f^O3Q2^fmO4O4eg01=ES3aflflO2g01=eflO1O6Q1_!s:+>J!s:%!u6$E!s+$!#NB$!#bf$cfpf0f5f2f4f1O!$=[$d!sR-!sL%b!s^-cfkf0fPf7f>f<f5O;!sZ%!$>7%!|x/!s/&i2e1a!ud$!$@T$^!t,-_!t#%fYf0fCfBfUf3O:i2f1!sQ%ff0O1Q33Q36O1g01>oS3b!#PA'YO2Q3=O2S3cQ3?fC!$Ov$CS3d!y&'c!#P#-3?!s4$O2Q!sG+!#VH&ZO2Q!#V>$!sU-:!s4%3d!#9>%_Q!#L?+efe!#@6'eQ1Xfd!s>%ff_O2O2!#}2/wf\f[!#9Z$!s^%!t6'3bQ1wf]f\O2S3g!#9z%`Q1Xf_!#AR&S3hf0!tS&!td%g!tr0h!uI5wf^!#PS$!#v`2aQ1Xf`O!#GQ%!uS2bQ1Xfa!u;%ifhO!#Bc/g!s[$b!uP1w!zM$!#;b,!#8<-w!#wP/AQ1=f2!#i~$!#7f$jQ2?!sR,!#wM,3k!#8W&k!s^&3f2!#7{,?K!#wP>!yK$H!s+$I!#7x&!$PE$!#wC%f0faf`f!#sv+af`O3Q2LQ3!s8'bfaO3S3l!z7%1!#O9$!#b]'aO1O3S3mO1S3ng01?nS3oQ3lQ3m!#SQA!w%%b!#8?-!#Wn%p!wa%a!sA/!wQ&qO<O3f8O4S3rQ3nQ!#ri&fcfbO3S3s!to,c!to%b!to%t!t\Cc!sZ'!tA+c!xT%!tt'3pO<S3uf1O4Q3tQ2Pfd!#99-!{W&v!s?'!s0%n!sI/n!sI%wQ2Pfi!s?/i!s?%x!#9x-p-!$?;$:Q!#n$+Q2c!s7$!s+/ef2g00DCS3y!uB$O4f2Q!s2/!sN%!s8&f2Q3DO4O4!#:i+i!#:i8!#;$?q!s+$xQ!#lj&!u5$zQ!#m/&Q15O2!#;@%S3{Q!#ls'i!#nt9b:S3|!t?83{O6!sf'g01@WS3}!sO7f4O6O8O8!#<W@!s+$Pi2g4__p!#l0$g!w/,!x|$f0f!yG$~!s5&1!#ks$j!}$%f!$A52!#ka0gf0!#3I%3Kft!#3;'tQ1XfsO!#Kw,Xfj!z]%kO1f7f8O5!#=|,!#=v$T!s+$U!s+$V!#>0-!s+$Zi2h4Hjk!#kE$!#l[$G!#<1$!#99%0O1!#3X&xQ!#4r&DO3!$&V'39fj!~X%S!s2$O2Q!|c&P!|K%!z]'!#g`$40!s?'!s0%mO1Q!#B%$h!sS/h!sS%1!{291!#]45g!zJa!#]A'vO3S42g00I_S43!#s<+S44!yX,0WHS45!sv844Q!yr:5O6S46O7!yuI!s+$Q!ys4:!x{&0!#r`%2!#9c+!#Ij$47f3O2S48f4!#Le/!#rZ/!y}+!s`%sQ!#DT%2fmO2!s5%lO1fm!yiV!y[:!#9N,211000!s'$!sR'!z%6ff_!z%4Hfa!z%+HfaO2!#9Y/_f^O3S49!#9Y1_!|1%^O1O3S4:O1S4;Q3oQ49Q4:!#7vB_!sh'!#7v'!#?'$!#e</O3f5O4S4<Q4;Q2Pf`!{0/`!{0%=!s?'!s0%j!sI/j!sI%>Q2Pfe!s?/e!s?%?!{lM!#7z-ff3!#7i,1Q2e!#7Wb!|3%y!#7E&4O2S4@O3Q43!#fN+S4A!#7P'!|1;6Q4A!{ng47f0!{h$f!#W<&2!{c%B!#cT$!{eJj!#<+'fp!#6U$oO1fpfj!{e~!{e-!#8:&<!#`q$SQ!#q9$O2g01JkflfkfjQ1UfifdO2S4CfcfNfU!uy$!$N~&jfeO2S4!$^c%Tf0Q1UQ4DQ!#?8&!#8}$Rfnf!yg$EfWf2f0!|L0^f]O3S4F!|L2^!|L%]!|L%GO1S4H!|L$FQ4G!|LC!|4-!#t-$]!|X/]!th$<O3f4O4Q4HQ2P!}c%!{e'!|y$S4I!s?'!s0%iO1Q3x!#AW-!#Sw1!s%/lQ2XQ2YQ2Z!zy$!$0z%!s%&2^O1O1S4JO1S4KO2S4L!sO04JO2S4MQ2`O3S4NO3Q!$14$!s{:4KO1S4OO2S4P!sB'_!sc&Q!sc+!$1q&O3!}l8!#B@+!#p~$!|r$RO4S4Sf1!sJ23!sJ&5O2S4T!#BnEg01EfS4U!#;f^!$1F&!#C;-4VO3S4W!~f$v!#WR'!sv@vQ3_!s|&4WQ3zO3!$0l&7!#CoA!twG4V!sy$Q!#=W-!s}`3EQ43Q4V!sr3!vjXr!vG0S4X!vJM2rQ2y!vJ-O8!#F,J!#6F$i2i4__x!#Yn$ii2j4__x!$l:$jQ!|K3!#3d&0!#6S$Y!$a}-Q4Yf4!#3_&!sL$4f5O2!$%}$SQ1Zf5O!$\g&3!$%3$Tf4Q1Uf3f5O!$\?6!#7P<i!s+$j!#]c$nO1fofjf:ftf9f@fBO8!#7IR!#gR%!#i=$faO2S4Z!$^8/4!#=P+!uW$!#=p/!#=a6!#=R+!#=C>!#4D94PQ!#3c;!#4@'4MQ2_O3!#3MJ4Rf2Q4T!#>6$!#3;76O2!#O$F!#33\4V!zi$S4[Q43Q3z!~vH3z!~v-[Q4@!~vN!#H_<4A!sdF!u_`rO3S4\!u_[\Q2v!u_7!#Jg98!#Q[$!#AvSi!~F%i2k4__x!#cB$k!#B86!~`44!#Jy$]!~3%Tf5!|4$]f3!|/&3dQ48!sR&!~L$!$#4&!sg'6!sg%^!$i|$Tf7!sg$^!sg'f9!~kS!s+$k!#CO+jf;fu!#CA'!#CW%fjf:f<f8O:!#3%R!s+$Ci2l3Hi!$VX$lQ33Q4EO1ei2m2Hx!s;$!$V~$3g01LNflQ4CQ!#RG%3e!#B;/[fZO3S4_!#B;1[!#B;$!$Oi$4`O1S4aQ3oQ4_Q4`!#B;B!$Nb,!$NR0O3f1O4S4bQ4aQ!$N9/!$NC0!$N4$a!#BP-!#^^$4c!#B26!#4G1MQ!#@c5S4d!#4=2ef1!#KL+S4e!#KH_!#<u$!$2Z,!#=ic!#@>,!$JBF!#>F%!#],&!};K!vb'SQ1Z!#Ky$!$/g$ZQ4B!$ph5!{\&f0flfqfZf?!#oD%!{#NQ!xmN!x^9!s%$!x>4!#E]$fO!#PX`4WQ43g00Kl!y:$!$8,$\O2Q17O3S4f!xNg!$O++y!#D8$!#CD4!#8'F2!sf,f!xdR!#6y-!vt01SQ4Y!$uj%SQ4B!#AV$SQ1U!s3+^!y,=!#5c-f0!$7+$kO1!yB$Yf=O6!yBSfIO;Q1YfjQ!#Pk$O4g01A;!#po$g01A`S4gg01BDS4h!#q,%3Tf[f!wx$_!s8%O3Q1_!#q,$Q1BQ4gQ4h!#pB%3Tf]!#o;$!$:o5f1!$%F&FQ1af_!$:\>1Q4h!#p-%!$%^-`O1f_O2S4iQ1D!#pC23S!#\3$4h!$%&%4!#e[%Q4h!$hg/3V!sO$!sC%S4kQ4j!s@'X!s@-g01B^!$%9C!#p<04!#:G$!#p<'Q1zfaO1f`Q2:Q4h!s5+!xt+!#nv%!$%++4l!#Eh'!#8f+4hQ1XQ1Sg01CAS4m!sn&Q4l!$$pA!#p#'3qO<S4n!#uu$`O!#TK,!#]M%oO<Q2LQ4hfa!tm+!tj&!sJ+p!t`5Q4m!t3/!t-,4oO<f1O4Q4p!#gM0!#g>@!#g/0!uK'!#^;1!#9RD!#m49!#NlB2w!#8u+!#m^+!#Dw;X!#3fIu!#9v/!#9AQ3~!#md'!$pp$!#NG%30f3!#9H>Q!#AP$Q!#bU$f7f8!#9RTi2n2H!$GI$nO4O3!s0'!#f<&DQ4i!$+b1!{E&S4q!s:$@fqfpfiQ!$+e5TQ1afaQ1z!#wn%4rfcO4fT!$+h8S4sf:Q1D!$+k&pfof!%CP%fSQ1af`!tL&O2fb!#L^$!$NS'zQ4rO1S4t!t@$fbO2S4uO3S4v!#C$&Ug01CcS4wQ1Zg01D@S4x!{f+!}\$b!}\1yO2O2S4z!s:/{Q!sf$Q!sa-!#zB%O2S4|!$OSD4tQ4{!~0AQ4rQ4z!$Ow83aQ!$Ow+!#=k$!t^&!$r#%2!#4`-S4}g01D]S4~!}x/!wV&Q4y!#3aA!#{//OBO<Q4uQ4|!tiE4}Q!tA1!sq0B!#46'bfa!#46'!#~|,2S50!#468!sm-!#5O0f2O4Q5!#d4&3s!#Hk$3tO1S51Q3oQ3sQ3tQ3uO3f9O4Q51Q!#}+/!#}60!#}#+3xg01EDS52!xe,g!tx%!#u,$5!$,1&N!$ny%!s7$!z2%!wb%53O2S54Q53!$P2'SQ53Q1Z!sO+54Q1ZO3!#WF$!yw-h!t8%i!yw%!sP$!tV-i!zx+j!zx/O2S55!tc35!tc35O2S56Q55!tc/5!tc06!tc9j!tE+k!tE1!tp%!#Y$0!#QB3!#eF:OO1S57O2S58!#Xt,!sK%[!s+$\Q4LO3!#eZ$59!#Y5,!sy:57!#<P$!sj158O3!#Z-,`O3O3S5:!ss45:!t+858Q59!#ZW5!#g&F!#Zk&4!#MZ+!#Zr,!#rG'!sE-!sQ1!#Z}C!#Y&9!#X[8!#W696O6!#<2Eg01FJS5;!s7$!#gl-!%^8&!|&%<!#I/&!$+L&1!$}-$5=Q2t!w@%>!#Xx+!#ZTV5>Q43Q3E!#ZFG!#>=$!sS+!#\v^!tyV3EQ3_Q!vR%5<Q5=O3S5?!u/IvQ2wQ!sS+!vJ[?!vJ1!xp:7O6!v8G!#B^V5=!u>$<!#B^K!stC43!st,!#C0K!#D1/8!#_d]gi2o4__p!#<c$o!#5E53dQ1Nf!#B'$:f0Q4xf3Q30O2S5@!#6w-@!#6w,!$ca$3!#_r&!#7j'4xf4f3O2S5A!sQ+2Q5A!sn/A!$dD$6!#73$!sI$4f5!$3t,Q1Sf5f6!#83'1Uf4!#7j+f5!$xq,!#`QNg!s+$o!$bq'5!u9$!u/+Q!#lZ$!#9,%o!#9,4!sE&!#a$$5f3f4f6f;f<!#`{&i2p!$fK$!#}Y$pi2q!s6%!#R~$qi2r2z!#Fz$ri2s2H!s2%si2t2z!#FR$ti2u2H!s2%u!s+$!#ag@nO4Q4vQ37!#E6%1afbQ1z!$4i%5BO1S5C!sB$@fsfr!$J}2mflO4fkO!$J}0WfVO3f0fe!$UA+Q!$LC$rQ1Ufqfl!$f&+@frfqfj!#G#%UQ5BfdO4O4f7!%J,&rfq!tE3lfkO4!$ct$!tE-VfUO3Q5C!sg%e!uB$fcO2f0!#V_%n!s+$^!s2'012d!$J6$Tf^f_!#TQ'4iQ3RQ3YQ!$Td&!#RW'3T!#Hl,!$Td%`O1Q4l!$TP6Q3\!#PU-!#RJ,4n!#DK$3Tf`!#DK$!sq+!#DK+D!sxD!#DK11O4Q5D!#Q[~!#Q[9!#:,B3_!#c;R!s[&|!#4n'!#c9N!$[@'Tf1Q30!$/{6!#Pd$j!#EO'f8!#Oz%!#k7R!#P\63R!#P\-4qQ4sf:!$UE,pfofhfSO4!{{&qQ1Ufp!$bM%U!{[%qfpfifTO4f6!$U@1!zw-n2002!%mD$!$0t0i2v2b!$0z$v!s+$?i2w3Hc'!s3$w!s+$]i2x3Hj!#p\$xf0O1i2y1sn200112y!sw%12f1112I!sX$y!tT-!$T6$d!s+$b!s2'!$U=+!$Ts<!sR$Fi2z3HW!%-P$!%l3$F!sYC!sL$!$U=&!sRAGi2{3Hf!t,%{!s+$c!sY?012<i2|3vs!sY%|i2}2v!s2%}!s_&!%nG:!sK$@!s+$A!s+$B!s+$C!s+$D!s+$!$WH$!u7%!%mmSi2~2I!#RH$~i302L!te$3!u+%!s+%1!tq%i311p!x,%3101!tu+I!sK$ef0O!t9%;i322Sb!sm$2i334mem!s{%3i343mem!s3$4i351!u'$35o").
Qed.

Lemma fields_agree_field : forall F mem mem' Sb L vs size k o w v,
  fields mem Sb L vs -> nth_error L k = Some (o, w) ->
  layout_others_disjoint L k o w 0 = true -> layout_within L size = true ->
  agree_out F mem mem' ->
  (forall x, in_franges F x -> Sb <= x < Sb + size -> Sb + o <= x < Sb + o + Z.of_nat w) ->
  cell mem' (Sb + o) w v ->
  0 <= Sb -> Sb + size <= 2 ^ 64 ->
  fields mem' Sb L (list_upd vs k v).
Proof.
  intros F mem mem' Sb L vs size k o w v Hf Hk HL HW Hag HF Hc HS HSz.
  pose proof (fields_agree_field_aux F mem mem' Sb L vs size o w v 0 k Hf HL HW) as H.
  cbn [Nat.leb] in H. rewrite Nat.sub_0_r in H. apply H; try assumption.
  intros d Hd o' w' Hd'. cbn in Hd. subst d. rewrite Hk in Hd'. injection Hd' as <- <-. auto.
Qed.

End WithSegs.


Lemma bytes_read_at : forall segs mem P n f i a v,
  cells segs mem P 1 1 n f -> 0 <= i < n -> 0 <= f i < 256 -> a = P + i -> v = f i ->
  exists bs, rdn segs mem (zw a) 1 = Some bs /\ bytes_le_to_Z bs = v.
Proof. intros segs mem P n f i a v Hc Hi Hf -> ->. apply (bytes_read segs mem P n f i Hc Hi Hf). Qed.

Lemma u16_read_at : forall segs mem P n f i a v,
  cells segs mem P 2 2 n f -> 0 <= i < n -> 0 <= f i < 65536 -> a = P + i * 2 -> v = f i ->
  exists bs, rdn segs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = v.
Proof. intros segs mem P n f i a v Hc Hi Hf -> ->. apply (u16_read segs mem P n f i Hc Hi Hf). Qed.

Lemma cell_read_at : forall segs mem a w v v',
  cell segs mem a w v -> v' = v mod 2 ^ (8 * Z.of_nat w) ->
  exists bs, rdn segs mem (zw a) w = Some bs /\ bytes_le_to_Z bs = v'.
Proof. intros segs mem a w v v' Hc ->. apply cell_read. exact Hc. Qed.

End FXG.
Ltac cells_range_auto :=
  first [ lia
        | match goal with
          | Hb : forall j, _ -> 0 <= ?f j < _ |- 0 <= ?f _ < _ => apply Hb; lia
          end ].
Ltac symex_read_hook ::=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
