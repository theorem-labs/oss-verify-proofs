(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/E1/MemRel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MemRel () := KReplay.lz_vm "##gRI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf23nat!sE>4list00C;9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2E16MemRel3FXG8WithSegs5cellsC56Stdlib6ZArith6BinInt1Z2le!sB<6of_nat!wM>Z01!sd<3add!sC=mul!sC=pow!tC@2C!wx<length!w925Logic2or!wS4!s@%3and00!vB>t!sB34Znat5Nat2Z9is_nonneg!sg<>pow_po!sN'!tR84True!tS>:pow!sf&K!ygA2I4!sj&9micromega:ZM!s1';!t#%!z#$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK2K!|q@!sEB1!t5K7!v+N1!wLB!tC76VarMap1t03!sD@2!sD@1I!sD?!x@75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#53<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!x{F3Op203K!uOA!xm=!#9'&2!uQF!t~F7!sIE2!uII5!#;SF!t`F3!sIE5!yL<8B!ur&!sH6!|y-CZ!sT$Checker_soundK!#7{7eq01!zC=bool!#?/-!sF81I!t$;0!ttA=!tt0!sR6!}M&4find!wkD!#43%!v}?3Pol!x]8!sG0!shD1!#?Y~gs@cell_write_other!{pF6C8!tah7CatExec6wbytesC9!u_k:SymEx2Expr2zw!#==;8eqb_spec!zR<7reflect!#>&=3eqb!wi~egs4cellC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!vx%!|B78eq_ind_r!u4~egs?!yw-same!tZ83not!}I+!w$&:!s,%_dec;Z_lt_le_d!wr46Specif7sum!#3F7!#D}+!#:]F7!#7DH!#4385False!tP>2!|FrD!#Gg$_!xZ0!#6^<prod00!#H];8list_ind!x~~egs6fields!t3~egsFlayout!#5$$s_disjoint!tC~egs=!tC&within!w-23Nat3add!{L+5Lists4List9nth_error!#@7C!#FH=!xM$!#OI+5!|L$8PeanoNa!tN%le!#4Y~eg!yZ&upd!ut7sub!|%8!#Md$1!zW<9andb_prop!sI<3orb!up@eqb!#7h<leb!t$<4and!sa=6leb_le!#?45;ZifyClasses;rew_iff_rev!sQB5mkrel!#5z77iff_sym!#R==7inj_iff!t3B6mkapp2!vO@!#Ug5!t73!{4/!uD<app!sn>8inj_succ!soB7!v`&!#BvJ4!#W9?3!up?6eq_dec!wI86!#;y$!sB<sym!#F=A!#X\25!tI$!#W[-!ta7leb_g!#W~>6inj_lt!|m83an!~vCsu!|L@8sub_diag!sK@leb_refl!x9+4Bool!s'$8or!}w&!w?Ab_eq!xxB9not_morph!#=eE3!u#D!#D+?8BoolSpec!#\y4!w}&!#[K-!x#;!#`C4!x#4!#`e<3max!sC=!w~/!t&5;!|k%b_!sj?8max!u|$!vmF5!#P[D4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section FXG. Context {fx : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.FPState}.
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
  ltac2:(KReplay.run1z (kr_t_MemRel ()) [] "#%#Ip%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;Q10Q11Q!sD%S18O1pB1000g002]S19Q19g003;Q!s1$Q19!sE%!s=&ZS1:Q18!sr$4:S1;f7f6f5f4f3f2O6g005^S1<g006:S1=f5O1f6O2Q!s9%ZS1>f8O2S1?!s8%78S1@f9g007US1Af8f6O2O2g008!s'$OS1B!uV$!uN&CQ1BQ!uF%DO2S1E!t%$Q1>f5O2S1F!s3$@f6Q1=g008mS1GQ18f5O2O1O2Q1E!t&$9MS1H!sQ&<Q1Af;f9O2O2f7!su&@f7Q1=Q!sc%6!sc%f<O2O2!u}%9gS1I!tG&0O2S1Jg00:BS1Kf0f;!u8&:^S1L!sj&9O2S1MO1!sZ%!t&$M!t`%Lf>!s=-f>O1!sc$;CQ1CQ!u[%NQ1K!sE$C!ud'!s?$!s<'EO2!wi%!s+%S1O!sK'CO2S1Pg00;kS1Qg00<G!s|%f1O3pB0000i202HapB0120S1RQ1PQ1Q!sf'!t$+S1SpB1!sI$TQ1IQ1FQ1Kf5f@!vN'Q1AfCf6O2f!tr$AfCfA!vp$4!vD&7O2S1UQ1Kf8!sI%9!s%+g00<kS1Vg00=KS1Wg00>7S1Xg00>cS1Y!sI%?LS1Z!s1%@5S1[!s1&^S1\Q!s%'g00A=S1]!yB%^O1S1_O1S1`O2S1aQ!s[$Q1]O2S1bO3S1cQ!t+$Q!t#'A\S1d!s7$BQ!|o4!s%~!s%f6!~J%!s$~!s$2S1eO1S1fO1S1gO1O2S1h!vg%!w-'_O2S1i!s4'^O2S1jO3O3!sL'!sU2\Q!x#$2S1kQ!sO%O3O3g00BES1l!{{$C1S1mQ1WO1O3Q1:!s0$g00CQS1n!sj$n!x6%CoS1oQ19f4O2S1pf2g00DMS1qQ19O1O4S1rf1Q!sI%3O2O4g00DkS1s!sF$g00EIS1tg00EmS1u!s;'FXS1vg00G7S1wQ1wg00GWS1xQ1tQ!sL&Q1vQ!sB$Q1xg00H7S1y!sB;[S1z!t}%IFS1{!u6$>O2S1|g00IiS1}Q!s<&!}}$~!tt$JPS20O7g00K0S21Q1wO1!tN=KR!s?7O5Q!s`+!tl8Q!tg$Q1|Q1}g00L6!s4$~Q17O3S22O4Q20O7O8O8S23Q!tTA!t1JYS24!s7$4O2S25!t1&S26!t,`!sz&!#95%2S27g00M<S28!sA%g00McS29!sF+:!tG&!tDa5Q1}!tJ'3O2S2;!s}4!sf>g00NHS2<!s1&kS2=!s|$;Q2!wF$>Q2;O3S2?!t4$!sB+:O3!w_-O8O8g00ON!t6,xO2S2@g00P0f0!{y$Pbg00Q<S2Ag00Q\S2B!|t$R<Q!s8$RVf0f2O2Q2BO3dg00SB!zc%f1O3O4S2Ci214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7!tD$!s%+PQ1S!#:4%2D!#9T%!yL$EQ1Kf3f4O2Q1<f6f3!#:;-4f5O2S2F!sQ%G!s9%6O2O2S2H!#<,-!s+2124!s+$5!s+$6!s+$7f0Q1=fFO1fEf:fGf5f7f1f@O8i287__arith!ui$8i292H0!u=$9i2:1H!s1$:f1f0O2n20010!s#$12!s/&i2;6__sat1!sg$;i2<!s6%2!s6$<i2=5cstr0!s5$=i2>4cstr!s4$>!ue,>f1O2f>!#<z$>!#@I&!#?t&:O2S2IO!#?t,2I!#?t&?!s=-f?!s<%NQ1OQ1RQ!#>;%!w9$6O2S2JQ1Kf6fA!#?~+AfDf7O2O2f5Q1?Q1Kf9fD!#>-0!s%$VQ1WQ1X!#<o-!#8`'g00SaS2K!s1%TJS2L!sE$4g00Tk!s<%ULS2M!s<$B!}t&Q13Q!s9&>O2O4S2NO!}4$O!#9X,!s%%`O1S2PO1S2QO1S2RO2S2S!#:9$!t]6Q2OQ1k!sE>K!s+$NO2S2TQ1a!sP5!#?:$CO2!#;822RO1S2UO2S2VQ1bO3S2W!t5<S!sH$!sE;!sz%2QO2S2X!s4'PO2S2YO3S2Z!tb9!#@v$gO1S2[!#5Y$\!t='YQ1iO3S2]!s`3aQ2V!st?!s%~!s%~!s%%!u|$!s$~!s$ES2^!wO%_!w6-XO3S2`!xi6c!s:2!x,+1jQ!xg%a!yG<k!yf+!sa%!t?+b!sa$!s$=Q1lO2Q!#Bh3!#B]$Q!#B:$!s1%oQ19!#6w$bf3Q!#B^'O4Q!#BJ%!#<O:!#?>fQ!#=e'S2c!#=h`!#<Z14!s/$!#?@+1S2dO2S2eO3S2f!#?&g7Q28Q2e!srg!v'&7!tfh<!s+$5Q2fO3!s}$2!s}J!#CQb:!t<$!#B$O!up'>!#AO1!s$'Q2@Q2C!#@K$!#@?$!#@6$!#@-$!#?~$!#?v$!#?n$i2?4__x!s:%?!t/$!s%-!#?s'!#?^/2f3O2f2!#<w$2!#?X$Q1Kf4!#Vj$!#WW&8Q1Af5!#W+$Q!#W|,9O2S2gQ1<f9!#WC'>Q1Af8!sR%!#@H=!#@`O!s+$?f0fFfIQ1=fGO1f;fHf5f7f9f1f2f?f@fAO=!#@e&@2H!#CN$@!#@k$!#@`<!#@V$!#@L$!#@C$!#@;,!uB$?f2!#Y%%UmfBQ1@fAQ1Af@f3O2O2f?f=f3O1f<f;f:f3f!#@Y/;O2S2hO1S2i!#@\,h!#6A$jQ1Lf@O!#@_,@!s?%k!#@b3UQ1Kf7fBO2S2l!sV'@fFQ1AfEf8!#DW$mO2f6Q2gQ1Kf:fEO2S2n!xu31!#@kA!#>m&!#@a$3Q!#@4$!#>u=BQ1f!u+%o!sh'TQ2X!sU4!sE/!#@=5!sE0b!t;=29!t>$S2p!tC%qQ!#?y3!sq,X!tW7!u`,Y!sE@1j!sEAkQ2VO!#:>,!tD'1b!#Aa%rO!#:;T!s+%!#:#$f2Q2bO4!#:M+pf3!#:R%6O2S2s!#:H~!#:H0!#9H&!#QB&!wA$t!#:]'u!t2g!#:]$7Q2:O3S2v!t'+w!#8`fv!#QT%x!t91eO3S2y!t9+z!#8tCc!vll12!vl1{!tT+|!ugg;Q2yO3S2}!#;L/S2~!u7g!#;,&S30!#;0O!ti+vO3S31!#;>i!#;6$i2A4__x!s:%A!tC$!#;G32J!#7|+3f4O2O2S32Q2HQ2JQ2g!#;3%6Q1Af7!#;3/U!#6q+8Q1Af9f:!sc%3!#;&r!s+$Af0!#lN+DO2O1S34fEfGf<fIfJf5f8f9f:!#;='>!#;=&B2H!#WW$B!#;C$!#;=U2iQ!#:7+!#:$7!#9w%@Q2mQ1=fD!z~$35!vI$!#9v$!#9m8!#9pN2d!#9p%S36Q!#R[>36Q1i!sEAk!sEA!#9c42q!sN'!#TG02UO1S37O1S38!uk%9!#8q7!#P|,2pO1S3:!#UW$!tA%9!#8m$3;!#9P;!tD$38O2S3<!us$S3=!u8<<!uW$S3>!#;,;V!sH&?!sH<SQ2VO3S3@!sH<X!u'&A!u'<a!wm:!#O~7!sY'!tg%BO!#<q=!uu$C!sH>!xN'!t?+!#<f7O!#<t6!zM8!#V&~!#V&~!#V&/!z1$!s$~!s$AS3DO1S3E!|3%F!y['!~>/!#;A$!~C+G!yT7!s`+3G!~C7!sE0k!sEA!~C>2TQ39O!}{@9Q!wIV!s%~!s%U!u9~!u9~!u9&!#EO%eO1S3H!z<E!s$~!s$~!s$R2Q!#974!#cl~!#cl~!#cl3^!uwF!s$~!s$$2S3IQ!#<f33IQ!#<X4!w>-3EO1S3J!sf%K!sG'!#=g$7O2S3L!#c~$3M!x'~!x'~!x'E!}f%3D!w%F!s$~!s$+2S3N!x&'L!#?V%O!#8x:2V!#U&'!sE/K!sE,!$+Q&!x$~!x$~!x$HE!vtF!s$~!s$+2S3PQ!#F333PQ!#E}4!wH~!wH~!wH53J!v6F!s$~!s$$2S3Q!{W'S!#LN63QQ!#I~3!|2,Y!#qT%!sY3!#wO3!#5u+a!sY8NQ!#J74!|y~!|y~!|y;!s\V!s%~!s%U!#Bk~!#Bk~!#BktS3R!za'i!#997I!sE,!#KR53NQ!#RA3!sx,j!#Lk7P!sE'k!}Z:!sE&b!#hu0!#DS~!#DS~!#DS4!|N~!|N~!|N+29Q1g!yrF!s$~!s$~!s$O2!#ZQG!s$7!#p[1O!#p]9pf2Q2s!#pX,!$'u$oQ19f7O2O4O4S3S!#pXd!$#&D!#p8D!#oUD!#ndCg00W\S3T!#mRU!#mD$!#nI&!#n#G{Q2tO3S3U!#m0/!$'Na!st&!$'CK!#pAC!#o^D!#o1-!#q,V5!$-D/S3V!#p$H!vd%31Q25O3S3W!un0!#p$2!#p-^!#o~$i2C4__x!s:%C!|+$!#p77EQ1?!#oZ%2F!$+_-5f6O2f5!$+_$5!$#`$Q!$\\'5Q1Af6!$\\%:!s^'f:f;!s[%!s8+;f<!$+x0<!sA+!#po%<!#q5+!$,8$=f;!tW,@f;Q1Af<f=!t9$>!sQ&!#qBU!#qTU!s+$Cf0Q!#qK$Q1=fHO1!#qR'7!#qT%=f>!#qV$fBOB!#qX$!#qR~!#qR->fA!#qB1!#5z$!#5v+oQ19f1O2!#5LB!{}-30!z:C!t8$!#vb%f1!wU-124f0fEf?O2!v#~!v#6@fA!#vH+@!$cp$S3X!#tZ7!vA3!$=z,2O2f1!$=w+!vSC!#}7I7O!$9Z0S3Y!w3,Y!~GI!u3'!ub$0f1!|d/@f1f2!|$3!{D+!z~'>O3!wZ~!wZ3HQ1<Q35!$Mj&3XQ2m!}y$!#y/T3LQ1b!#Fv12VQ2Y!s:3SQ3L!s:5!sN-2Z!sC1YQ1!$E-3i!sW%2a!#?i7!tn:2X!sm+3M!u34jO3Q3O!#@YB!#@$~!#@$,!$05a!$0#1tO3S3Z!#=UI!#@9W!|T'3ZO3S3[!tM$e!#@GNeQ2{O3S3\!#@Go[!#@GO!#?[D!#?-,!vEW!#?7%!v7I!v%%!$0f+7!#?`n!#?XD3!~p$!$]S&9!#?@04!#?V$:O2O2f8!#>k+f9O2!$1@$!#?i0;!#>},JQ1<f:!s\%!sv&Q33f;!$uK$!s^&<f=O2Q33O2!$1Ix!#>s&fGQ34fE!#>s4!#>q$!#>m$?!#78fO!s4%9!s+$:i2D2Hi!sr$Di2E1!s1%EQ1;g00X@f>g00YVf8O1f7O3f=!$Ef%9O6ei2F2Hd!sV$Fi2G3Hbn!s3$Gi2H2Hb!s2$Hi2I3HP!s?%Ii2J2HP!s2$Ji2K2Hw!s2$Ki2L2Hc!s2$Li2M2bs!s2$Mi2N1!sn%Ni2O1f!s1$Oi2P1!sw%Pi2Q1!sj%Qi2R2st!s2$Ri2S1!t5%Si2T3mem!s3$To").
Qed.

Lemma cells_write_cell : forall mem P st w n f k v,
  cells mem P st w n f -> Z.of_nat w <= st -> 0 <= k < n ->
  0 <= P -> P + st * n <= 2 ^ 64 ->
  cells (wbytes mem (zw (P + st * k)) (Z_to_le_bytes w v)) P st w n
        (fun i => if Z.eqb i k then v else f i).
Proof.
  ltac2:(KReplay.run1z (kr_t_MemRel ()) [] "#&Bsp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;Q10Q11Q!sD%S18O1pB1000g002]S19Q19g003;S1:Q!s4$Q19!sH%Q!sC'4:S1;f7f6f5f4f3f2O6g005^S1<g006:S1=f5O1f6O2g009gS1>Q!sA%ZS1?f3O2S1@g00:BS1Af3f5O2O2Q1<Q1?f9O2S1B!sU%78S1Cf:g007US1Df9f7O2!sz$8!s'$OS1E!ut$!ul&FQ1EQ!ud%GO2S1HO2!u&$>!t&&0O2S1IQ1Af0f9!sp&:^S1Jf;O1!sJ%Q1=f;O1!sA$;CQ1FQ!sq%KQ1A!sE$F!tx'!s?$!s<'HO2!vB%!s+%S1L!sK'FO2S1Mg00;kS1Ng00<G!s|%f1O3pB0000i202HapB0120S1OQ1MQ1N!sf'!t$+S1PpB1!sI$Q!uI,4O2S1RQ1Af4f=!ti&CQ1Df@f5O2f@O2!s3%>O2O2f3!s\&6O2S1SQ1Af7f@O2S1T!sx,?O2S1UQ1Af?fA!sx/D!wb%VfDO2S1W!s9%B!s~$;!sb&AO2S1XQ1AfB!sL%Y!yY+!yP%<kS1Zg00=KS1[g00>7S1\g00>cS1]!sI%?LS1^!s1%@5S1_!s1&^S1`Q!s%'g00A=S1a!xe%bO1S1cO1S1dO2S1eQ!s[$Q1aO2S1fO3S1gQ!t+$Q!t#'A\S1h!s7$EQ!|X4!s%~!s%f6!~3%!s$~!s$2S1iO1S1jO1S1kO1O2S1l!vg%!w-'cO2S1m!s4'bO2S1nO3O3S1o!sO'!sX2`Q!x&$2S1pQ!sR%O3O3g00BES1q!}3$C1S1rQ1[O1!s?$3ZS1s!s5$g00CQS1t!so$t!x>%CoS1uQ19!{u%vf2g00DMS1wQ19O1O4S1xf1Q!sI%3O2S1yO4g00DkS1z!sI$g00EIS1{g00EmS1|!s;'FXS1}g00G7S1~Q1~g00GWS20Q1{Q!sL&Q1}Q!sB$Q20g00H7S21!sB;[S22!u$%IFS23!u9$?O2S24g00IiS25Q!s<&FO2S26!tt$JPS27O7g00K0S28Q1~O1!tN=KR!s?7O5Q!s`'!tl9Q!tg$Q24Q25g00L6!s4$6Q17O3S29O4Q27O7O8O8S2:Q!tTA!t1JYS2;!ub$4O2S2<!t1&S2=!t,a!sz%!#8c%2S2>g00M<S2?!sA%g00McS2@!sF+A!tG+B!tGa<Q25!tM'3O2S2C!t$&!wAHg00NHS2D!s1&kS2E!s|$CQ2>O3S2FQ2CO3S2G!t4$!sB+AO3S2H!u9+IO8S2JO8O8O8g00ON!t?+20O2S2Kg00P0f0!|0$Pbg00Q<S2Lg00Q\S2M!}0$R<S2NQ!s;$RVf0f2O2Q2MO3dg00SB!zr%f1O3O4S2Oi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7S2P!tG$!s%+MQ1P!#;^%2QQ!#;H$3!~]$2RQ1<f6f3!#:Z-4f5O2S2S!sH%T!s9%6O2S2UO2S2V!#=S-!s+2124!s+$5!s+$6!s+$7S2Wf0Q1=fGO1fFf=fHf9f;f5fAO8i287__arith!uk$8i292H!u[%9i2:2H!uu%:f1f0O2n20010!s#$12!s/&i2;2H0!sL$;i2<1H!s1$<!sW?=6__sat0!tA$=i2>!s6%1!s6$>i2?4cstr!s4$?!v6,<f1O2f<!#>d$<f:!#Bg$Jf<O!#AF,<O1O2Q1KQ1LQ1OQ!#?e-5O2Q1Af5f>!#AM+DfAf6O2O2f4!sL&7O2S2XQ1Af8!#?9$!se'@O2S2YQ1Af@fBO2S2Z!sk,Ef:O2S2[O2f<!sU&!sI$\Q1AfCfE!#Cb%!s%%ZQ1[Q1\!#=}&!#>-'!#9w4nQ1pO3O3S2]O3O3Q1qO2Q!#9`'Q!#9[%!#9P$!#9$%2O2S2^f1Q1yO4Q!#9$%!#3&;!#5teQ!#4C,_!sug>!su+`!suaA!su$!#5/O!tR'F!tR+a!#4N$O8Q2KQ2O!#3A$!#35$!#3+$!~|%!~t%!~l%S2b!x\,2QQ1@!s%$<f5!~F+?Q2SO2S2c!~&MS2d!}|%HO1f>fI!}z$6fBO7!}o'@2H!t\%@!}u%!}8=!~1%!}i%!sL?212=!}J%!}B-!{W$=f2!}5'=!}5/=!}58SQ1Af6f?!#5<-Bf>O2fB!~+%Bf@!};$5!|K&8O2S2eQ1Af9!sI%>Q!#Hy$AfC!sk/F!|u%ffFO2S2g!s9%DO2S2hO2f=!st&!sY$AfDfFO2Q2PQ!#5f&IO1fHfFfJ!vj$1fCO8!vj'A2H!xB%A!vp%!vjB9!#5{B!#50&B!#5@$!yR%B!#582>f:O2!#4M$Df>f<!w%'>!w%/>!w%72XQ1T!we,Cf?!vn$6Q1BQ1Af:!uz%>Q2\Q1Y!sN,GfCO2S2iO2f!#5=&D!vK%EfGO2Q2bQ!z5'JO1fGfK!vI$2fD!z5,C2H!{_%C!vO%!vIB!z[F212Bi2D!vI%3!s6$D!z?3?f;!#Rs%Znf5f<!s1$[PS2jQ2NQ19!s:$3g00\3S2k!sH%O2Q2kf6f=O2Q2LQ!sQ+7f>!sQ%PS2lg00X@S2mfFg00YVS2nQ1CfEQ1DfD!#8R$oO2O1g00^3S2p!w1&3!sK&VO2fCQ2LQ19f1f?fAf9O1n!uZ'20000O4f1!tG&8f?O3S2qg00_0S2rQ19f@Q1!#U\$!#UR%C!#Vn'!{X&1O2!{/%hO!#:e,G!}G&2lQ2mfJQ!u,%IQ1DfHfDO2O2O1Q2p!x`%!t}%!sC&3!y@$GfCO!#3v$;!s+$<i2E2Hi!s2$Ei2F1i!w~$F!y[$YQ2Z!tc/EfAO2S2s!#;/$DfE!u+-?Q2f!wc$_NfIQ1CfHQ!z-$FfBQ1JfF!{A/F!#Fd$t!#=V8!~B$uQ1AfFfHO2S2v!s`'CfLQ1DfKfGO2S2wO2S2x!#3T,!sS$yQ1AfIfKO2S2z!s{,JO2S2{Q1AfJfLO2S2|!s{,PQ1DfO!sY%}O2S2~O2fF!s_&LO2S30Q1AfMfOO2S31Q!#C{/!#=|1!#=p/g00SaS3!#Gq%TJS3!#M_$3g00Tk!s<%ULS34!s<$E!#Iu%Q13Q!s9&?O2O4S35O3O2S36!#Qa,dO1S37O2S38O3S39O3!tP1!#VH'j!w2$3:!s?&!t[$Q35O2S3;Q1m!#?V$!s`-!sP,;!#?|%!sE=fO3S3<!tI;2@!tL$S3=!tQ%>!#Sv3`Q37O1S3?O1S3@O2S3A!s{$!sx3!#A_'e!u$$S3B!td;1m!uJ7!#BH/!sE?pQ3A!sE%!s}2f!uc&C!#Un&!s$/!#C6@!#C+$!#CA$vf3Q!#UW'O4S3D!#CA~!#CA+!#NY$>!#NY$3E!#A+&3F!t'D!#CqaD!ve$E!#P>$3G!t[1;!s/$@!#Rw'!y<$HO3S3I!tp+J!tNC!u:F!tpE2CQ3IO3S3K!tp$!#VY&S3L!wDg!#Eq&S3M!#EtO!ti+EO3S3N!sl+O!#F&&!#F0R!s+$7!zH$!#F6-!#9R&2f3O2S3PO2Q1RQ2V!s@,5f6O2S3QO2S3R!#8^$f5Q1Df6f8!#8P$HO2Q1S!#6R+7Q1Df8f9O2S3SO2!#hY0!s+D!#R>7f0fQfOfSfTf9fCf6f=f<fIfJO;!#@1&G2H!uZ%G!#@7$!#@1A!#CzE212Di2H!#@1$4!s6$H!#@1&!#:s$!#:d42uQ!#:Q%CQ2x!#B2%!vB&f5Q2yQ!#:7$2{Q!#9|%CQ2~Q1=fN!sN,FQ30Q!#9b2!#9e9!#6X43@O1S3TO2S3U!#61%V!#8p;2!}:$iO1S3WO1S3X!tT%!t%%U!#5O%Y!#62:3AQ!#9y$Z!sH>!#9?5!#7{/pO3S3[!sg<8Q1e!sg>m!tr&\!#8E=38O3O3S3]!sH&2]!sK,3CO3S3^O3S3_!#8&P!#fA$!#TE,5!#o7$!#fb'3`!#TLg=!#5\d!#6Hf!#5eD!#58,!#6/W<!#Uq03a!#6/I!#9^$NQ2<O3S3b!#7l/O8S3c!#61`i2I4__x!s:%I!x]$!#6B1R!#6'+!#a%$3d!#G?$!#`g&7O2S3eO2Q!#6?29O2S3f!#6B/f:f8O2S3g!~|&1Cf8Q1Df9!#^K$S3hf;O2S3i!#x33!#6^^!s+$If0fQQ1=fRO1!#6k';fC!#6k&fLO!#V%$8!#6gt!#6]-O!w@%;!s+$<!s+$Ef9f0f8f7f6O9i2J1e!s=$Jf0O1g00a<Q2q!s0%Uf9f@O2g00b<S3j!#V^$@!wV$f@!#|T$Q!s=%:!#yE%fAf:!#~W$MS3k!w='DfF!w/%l!#NH$f!xA&gQ3lO2O2f0Q1Af;fB!t:%\!s^,Gf<O2S3m!#Sd$iO2S3n!#89&i!s;$3mO2S3o!#9=<!#{6&HO2S3p!t%,Kf@O2S3qfKO2Q2w!#U%$!#z~%KO2S3r!#9S21DfOfDO2S3sfOO2Q2}!#9W=!#LA:!#z9~!#z9}!s%5kO1S3t!#yXB!s$~!s$%2S3u!#:~&!#NR$!#P&$4Q!#OU$Q3;!#;94!wK~!wK~!wK5!#Ik%!s%~!s%~!u6%3=!xSF!s$~!s$~!s$JS3v!s/$!#DZ';!#U1/1`Q3TO1S3wO1S3xO1S3yO2S3z!{=~!{=~!{=D!{:~!{:~!{:,3X!x_C!s$~!s$$S3{!sKE!s$~1S3|!#7@$}!zX'!{62yO1S3~O1S40O1S41O2S42Q3zO3S4!{<<!#5C~!#5C~!#5C-!w_~!w_G!s$&2S44!w`040O2S45!#ak7!#;r~!#;r~!#;r2!zR$!s$~!s$H2S46!#85&z!#dS'!#7j~!#7j~!#7j~!#7j~!#7jC2@!u9~!u9~!u9'2@Q3W!zMF!s$~!s$~!s$~!s$r2!~J-U!~J4!#bN13xO2S47Q42!sP5!#LQ&47!#a\$48!sH>!#`s6!#3]&3{!#44$9!sU-fO3S4:!#8F~!#8F~!#8FB!s%~!s%~!s%&3=O1S4;!z%F!s$~S4<!sKE!s$~1S4!#{A$4!|?2wO2S4?!#z%6!{F,?!{F&@!|?5!#k13!#F-13?O2S4A!}q8!sP'4!#k}%4B!sH>1eO3S4C!tr3!uD'38!#|<7!#Fv,!wG&2S4D!sZ-!uN$E!~g;1e!#?F64>Q!#~434DQ1g!#37;v!#4v,1m!v'$S4F!#34~!#34~!#34B4!#W5~!#W5J2Q!#q:3!#De'1n!xg&GO!$&=&!#IC+p!sB&HO3!s$S!#qWA!$&V&2!#qW%6O2O4f1Q3`O4S4I!#qR~!#qR&!$T2Cg00c6S4J!#p>U>g00cZS4K!$H,+O6!$$Bf!$T,'4L!$&>fHQ2CO3!$U=/3HO3S4M!t6+N!t6Da!tXaGQ25Q!t?+!srD`!ung!$ZW&!$Z:&1O2S4OQ4M!v'&9!t\K!wyE4O!vi+P!suaAQ2?Q3!xp,Q!suD!$2D+!$ZG&!s$7!#vtR!#vl$i2K4__x!s:%K!vn$!#v}62R!$Ac%4f5O3g00dAS4R!#uH$!#wB%2UO!$?s,5f7O2!$UC$Df5f9O2S4SO!$Aa,6f7O2S4T!s[/7f8O2S4Uf7!s^%7f;O2S4VO2Q1B!#w~%>!#wQ$=!$/?,UQ1Af=!$LG'?f>O2S4W!#t>$!$oI/>f?!$IQ-@!$/aS!#xSg!s+$Kf0fT!#x[-HfSf9f;f<f?fCfDfEfFf6fIfJf1f2fLOD!#xg~!#xg'3i2L1l!s_$Lf0O1Q1<fBf;O2g00d^Q3nQ!#vTA!#vK'2wfKO2Q3q!#vB&!#v942}fOO2Q3s!#v0:!$0^7UQ4A!#;N'3V!#?X0lQ!#BR31lQ!#BD31lQ!#;q$!s:/pQ3U!#<,'1lQ!#;w2!#;S:!$>f~!$>f$>!$[%/!srC!#;2WAQ4K!$+J+!#;,D!#:XD!#9jD!#5RE!v5C!#6I,!#9jM2I!#6<bQ1!#5z1<!$=7$!#5}'3O3Q!#5x11D!%$H/CQ2Uf4O2Q3eO2Q1A!#5U$!s/%9O2Q2e!sM&3S!#5n$XQ1Df8!$,|$!#4@jf0fQfHfOfSf9f<f?fEfFf5f1f2O<!#3w~!#3w+!#3r+i2M1s!s]$12M00021112L!s'$!sS$MQ!$+k%WQ2o!vc,o!$X|$V!$W0%UmfGQ1CfFQ2[O2fDfBf:O1!s8&sO2Q2p!$VB%4Yf?f:!w2$1JfDO!$Rb,D!#?2$Z!$Rb8=O2S4[!#9l$FO2S4\!s`'CfJQ1DfI!%%t$S4]!$hZ$UQ1Af@fIO2S4^Q1>Q!$Rg$HfJO2S4_!sd,NQ1DfM!%%Z$S4`O2fDQ!$Rw$KfMO2S4a!z701!$,%=!#pk&4!#AN%b!#I|%c!#J`0?Q4b!#5K+e!s4$S4d!#5F'S4e!t/&!s/5!$S_9!$&Q/!#Bz%!$&V%S4fQ4?O!#R43!s`'4f!$?3?4!$OP$O3S4g!#Px8!#D9/h!t^'6!uM$!#QT:3t!sU%i!sU,!#UA%~O2!t<%j!u_:;!uD@3;!uD:!$TE<4;!tZ%kQ4cO3S4l!wt1iQ4!v;=?!t[7!uL+4?!$CP$4m!sH;3U!sg$S4n!sH<8!t1:4d!sY;1pQ45!vc%o!u-91p!$EX&3^O3!s$C!#<s1!s;'!#<y%!#Q&~!#Q&'g00W\S4p!sd83J!$ACGI!$S{$4qQ25Q!$UJ'O7S4r!#=u|!#;q'O6S4s!#M+e!$Ua+4t!su`!u~%!$V{'4OO3S4u!t'+v!t'C!$Vfa!$XJ$!t?-w!v;aAQ2?!#PA-x!suD!$Zhf2CQ4u!#RY1S4y!vZD!$J4`3H!uc2z!yog!#R~+{!u6D!#W`+3OO8S4|O8!s$=!#S,X!s+$!#R}<!$Ek'3df3O2S4}!#Cs$6O2S4~!#@9'4~f3O2Q3dO2O2S50!$p3'7!#D[,S5!#?n'Df5f8O2S5!sU$3!t2'ff6!#Qx$6f:O2S54O2S5!$k,%Q4UO2S56Q1<Q!#D_&<O2S57O2S58!$G|$=O2S59!#@[%;O2S5:!t&%f:Q1Df;!$tf$Q1HO2S5;Q5:!#@M$AO2S5<Q1X!$Ha$?O2S5=!#@J+!u#$!sL$O2S5>!#S`{!s+%!#SfFOfMQ1=fPO1fFfQfR!#Sf%=fAfBfCfDf5f6fGfHf1f2fJOES5?!#Fr$i2N2H!xi%N!#F~$!#FxA!$vtE212Hi2O!$]C$5!s6$!zE%?!#ET&!#EE44[Q!#E2%CQ4]!%#^%O2S5@!$\v$<Q1UQ!#E$'!#Dw%CQ4`Q1=fL!sQ%A!sQ%DQ2{Q!#DmL4b!#Rk%!s:28O3S5B!s=31pO3S5CQ4c!#=;,S5D!t&&!s/+!#D_;6!#nT7bQ45!s:23>Q5!#U7+5C!s/&!#FT1!#AJ+2!#D~@5!#q}6!sE08!sE7!#AX31lQ!#q&3!$_&-!#A9$!sE=7O3S5E!#Az4!$_]7g!sp<pQ!$CG6!sE/!uE&!s?2f!s^&!s$C!xF&F!xF'F!#Bg~!#BgDQ!#AcE!#@uC!#@HD!#?ef!#?8D!#>cf!#>'f!#=VD!#=%,!$`I2!#<Z~!#<Z%50Q51Q53Q55Q56Q58Q59Q5:Q!#:G$!#:>$!#:5%CQ5>!%4$$!%Wz+5G!#:/~!#:/>Q!#9T&!#9Nt!#9DR!#WP-E!#=F$!#9E;!#W>-I!sR%I!#9FN4:!#7g0AQ47!#41+n!s4$!#3b,J!#3b&J!#3b-!#3^~!#3^6!#MyU4OQ!#xw0S5K!#3>d!$m/D!#tkF!#LG'5!#yf`4O!#tk05!#3TC!$nSO!#I06!#3Jw!%9$&4!#e{-2c!#H/&Qf5O2S5NQ5!%5V+54!#er$;f:!#IF&!$|5&;O2S5O!#3m%!#f5$!%LH$!|N,!#G~%<O2!#sye!#FyFFfO!#Fy&M!#Fy'!#Fw&5fGfHfJO@!#4>~!#4>'2rQ1:fDQ1!#K'%Q1CfGQ2fO2S5PQ1=f0!#F#$Q!v^$i2P1n!t4$P!#G>H5H!#G>,R!#G>?5I!#G>,S!#G>W36Q1!#_#+!#G0'!#E_:47!$V~$5T!s=3!#Cy$U!s]'8Q5E!#BJ7V!#5f&!s/4!#I$2!#ct-!$Cs-!#cC1!sN/!#D\5!sm07!sE7!%:,3!sY/!#H<5!sE0!%#Q=4f!t?7!sE/!#H[8!sE+!t'0!#gG14k!#JV-!s:&iQ5!#xg+!#eA4!s/&2!#JB64iQ5T!tZ55!#MJ3iQ!$G|3!#Le+8!uI74i!#Jj44iQ!#J=,4o!#dYG!s$,!#dc~!#dcIQ!#d^9!#]nE4u!#d[$5W!#d[/Q4w!#xCD!#<r~!#<r+!#<Ea!uO&I!#zgI!#<dD!$3jD!%+[f!$4%O!#JH~!#JH9!$~i-3f7O2S5X!#_g'Q1<Q4}Q5XO2!#}L'8f5!#>O-!%+:&Q4Tf6O2Q!%+6$!#_L$V!#`c'5!#}M$!#>?$Af=f<O2Q4W!#>a%!#>7%>!$3u+!#_4$>!%%$$UQ!#KV~!#KV@!#>d:!#^_=!#>n~!#>n&g008mQ18Q4YO2S5Yg00e8!#}H%5ZO6!#?6-!xP,CfGQ3lO2S5[Q1=fEO1O2Q5P!wl%5QQ5[!#BW$!#?>F!s|%5@Q5H!sf&RQ4]O2!#??6!sR&AQ5I!sR&SQ4`!sR$!#_XR?!$Lt$5!s=41nO3Q4m!#7o,!sf15!%>o3!$QN3!#9i+U!#<4?3U!#^n?3U!#=X9!%?$@!#_I7!$OT-!#xh:n!#aM0!%=v'!sN5!u+&!%=y4O!#;I:!#;Eo!#\wEt!#:#d!#\3E!#[Ge!#p^,!#=JV!%=6$3K!#:k'!#{TEKQ2<!#tg$!%Lw'!%~9$!#8r~Q!#qm,Pf2O2Q1Df2!#Oa$]!#8,+]!sA$3PO!#Or+4~O2!#P=%5NQ!$En'Cf5!#P5%!%>&%3g!t1&3i!%=|,<!#Y;$^!t1,^f;O2Q3hO2!%>-r!#88'!#oq5<fAfCfD!#Or%>!#Or~!#Or'5YQ5ZO6!$8j%@i2Q3Hn!%>$$Q!$7i$R1bi2S1rn10212R12S!$7p&J1112P!s_$R!s+$S!s+$9!s+$:!s+$!%P:$!%?7%!s+$FQ1;Q2mf<!%dz%;Q1Df:!%x|$!%dz$9f5O2O3f;f:f9f8!y1$L!s+$kf0f7O2f6f8f0!%g#2!t+%O6ei2T3HP!#Qi$Ti2U2HP!s2$Ui2V2Hk!s2$Vi2W2Hw!s2$Wi2X2Hc!s2$Xi2Y1v!s1$Yi2Z1!sT%Zi2[1f!s1$[!s+$Pi2\1!sd%\i2]2st!s2$]i2^1!t;%^i2_3mem!s3$_o").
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
  ltac2:(KReplay.run1z (kr_t_MemRel ()) [] "#&&Xp%1p%2p%3p%4p%5p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;S18Q10Q11Q!sG%S19O1pB1000g002]S1:g003ZS1;g00f\S1<Q!s9%;S1=O2S1>O1S1?g00g<Q1>Q1?Q1;Q1:O1Q1:!s%$=!s+'=g00g^S1@f:f9f7f6O4g00R<S1Ag00Q<S1Bg00iCS1Cf8f1f5f4f2O5g00Q\S1DO3S1EQ1AQ!sM$k8S1Ff9f7O2Q!sB%G!t3$A!t6%ldS1Hf5f0O2f4O3S1I!tT'AQ18Q!u+%Jg00m;S1KQ1>f>f3O3g00mYQ1>g00n;S1L!s[%f1f0O4O2S1M!sI$9gS1N!sp$:f2f<O3!tE%f1f;O3O2S1O!v`%i202w'pB1120i212o!s2%!v~&i221d!s7$2S1Pg005^S1Qg006ZS1Rf=O2Q!s5$78S1Sf>f:O2g008!s'$OS1T!xX$!xP&UQ1TQ!xH%VO2S1W!sc$Q1Rf:O2S1X!s3$Sf;g006:S1Yf:O1O2f<O2S1ZQ1@g00X@S1[fBg00YVS1\Q1SfAf<O2!y?$^3S1]f;!st%^O3fAf?Q1B!xY'g00n[S1_f9f8!tt$o;S1`Q1:f>g010bS1af8f9O2f:O4f>n010!s#$2!{4%bO4!v1%!s+Mi231k!v[$3i241j!s1$4i251v!s1$5i261w!s1$6i271o!s1$7i284size!s4$8i292vs!s2$9i2:1LpB012:!{#=Q1@f9f8g00C1S1c!y]&df6O4!zW%Q1CQ1d!zz,!zY$!sA'FQ1d!zn+!st$!zS/JQ!zF$Q1df3O3Q1MO3Q!y_'!yY%!yS/!yN%!xR&<!x\&Sf=f:O2Q!xm%XQ1Z!uA%Q1@fBfAQ1df0O4Q1@Q1[fCQ!xS%Bf>O2O1Q1]f=!y#%eO3fBQ1d!xO-Q1_!xl'fQ!xH%1Q1af:f;O2S1gf<O4f1!xF3hO4i2;2Hf!t|$;f>Q1@fAf@!t&$c!t#$O4Q1_f:f9O2S1i!t@$!tC&p-0!tO-f0!sX'!s-'!t;1g00;kS1jg00dAS1ki2<1zi2=1ln101129!sO%2012<12=f0g0119S1lQ1li2>1bn0112>!su'pB212>!vH&B!vH&Af=!vH'<f;O2O3!vr$!vE0i!v<%!t{,af9f:O2f;O4!u09O4e!z5$!wo%!sn'@fEfDQ1dg00<kS1m!w8$f0O3S1nO4Q1k!tj&G!tj&FfB!tj'Af@O2S1oO3fF!x45?f>O2!ts'!s}$3f2O3S1pQ1af>f?O2f@O4Q1p!x<3qO4f0!s;+0!u'%!s+$9!s+$<!to$2!w6%=!s^$121!w6&7O1i2?3How!sR$?i2@2Ho!s2$@i2A3HSz!s3$Ai2B2HS!s2$Bi2C2Hk!s2$Ci2D2HW!s2$Di2E2H!}c%E!tU-3!s+$4!s+$5!s+$6!s+$7!s+$8!ty%!|q$<!}-'?!~JA<f;!#:F$Q1EQ1GQ1P!}$&?!}$+@!}$4!w^$D!w^&C!#6A$Q1^O3fCf?Q!#5CV!#5>$!#59$!#54$!#5/$!#5&$!#4z$!#4t$!uEA=f<!xb$>f9f8O3!#4e1!s?$:f9O3!#4n<!sJ$;f:O3!#4wE!sS$@f?O3!#5$S@!v~+A!v~9E!v~&D!v~/D!tB&Af@O3!w0~1!{Y$!sV+=f0!yfJ?f>!yf9B!uf+C!uf9!~F,!uf-F!yf~!yfG@f?!w8%Q!#A`':f9O4!ys:!sL,;f:O4!z$E!sW,<f;O4!z5N!s`,Af@O4!zBXC!wZ+D!#<D;IfH!t?3CfBO4fAO3!#<Z,J!x+&I!#<Z&eO3S1rfI!sc3DfCO4fBO3S1sQ1h!xI$!#<$'HfG!sV3BfAO4!{T%!#<>+!#8j$!t+$s!#8L/f!#:;2gf<!#:5<!#8;4!sb$!#:@+LfK!t^3FfEO4f!we$nO4Q1Ng00\PS1tfMQ1SfLfGO2fFf2!v8$fMfLfEf1!vE+N!vE&M!#:k&oO3fM!t23HfGO4fFO3Q!#:1$Q1tfOQ1SfNfIO2fHf4!t+%PfO!s3%g011US1ug0128S1vQ1vg012US1w!v_$2g0135S1xQ1SfEQ1YfDO1O2fKO2O2Q!s=%KQ1YfJ!s=$EO2O2S1yQ1CfIfAfEfDg00@^S1zfBO1O5S1{f?O3Q!#JB%BQ1y!{D0{!s4$O2!sG-v!s%$w!yS$!tA'FQ1YfE!tA$L!tX-LQ1YfK!s=$F!s=%!t%-CfJfBfFfEQ1zfCO1!|f+!v~$S!v~&RfG!#>k&F!uE$3fR!w+3MfLO4fKO3!#>~1D!{~%!#>~,8f7O3S1|Q1afCfD!v@$4Q1|!yf5!ud3EfD!uM+HQ1YfG!uM$N!ud-NQ1YfM!s=$H!ud6MfE!}:%zfF!ud-ug013RS1}!sl$RfP!sv+PQ1YfO!xM,S1~Q1FfNfKO2S20fC!w~0~!t=/20!w~5!t/'Q!t/+QQ1YfP!w|/!#5--fOfL!s:+!wZ$X!wZ&W!sU$!wZ$KfJ!wZ$W!wZ3RfQO4fP!wZ4IfH!wZ2=f<O3S21Q1afH!{}$JO4Q21!wZ=!u@'S!u@+SQ1YfR!wX/!u@0RfO!s:+u!sc&UO2S2!sf'UQ1YfT!sf$PO2S23f1!v{/2!sw023!v{5!sy$V!tG2!t%$VQ1YfU!t%$Q!vm1]!vm&\fQ!vm'PfO!vm$\!vm3WfVO4fU!vm4NfM!vm2BfAO3S24Q1afMfNO2fOO4Q24!vm=!u2$X!u27YQ1YfX!u2$T!sF+!#<L$!up,!#Gq$!sC&Qf2f1O2!#:A$S25Q1Q!sF'!sU'!sG$!sU$S26!sO%Q26Q1Qf3f2!sa'g0140!s`%f1n20!u3'1!u4$000i2F1mpB012Fi2G1n!s1$GS27!to&!#>f%F!s+$GS28f0Q1Rf[f2!tu$!s2$O2Q27Q!sA%Sf]Q1Yf\O1O2S29fX!#<r$QQ29fXO2f[fHfYfXfWfVQ1zfUO1fTfCf>f9!#=k&=Q1!~;$VO!u,%U!vK&!#>1/f`!#=r'fUQ1zf4O1g014PS2:!sl+fZ!s@&O2S2;fY!w\&:Q1!{N$ZO1!s0&4O1Q1T!#YP$2S2<O2S2=Q1YfYO1O3g015;S2>!#AA&AQ1=O1Q1Y!st%O1!#AT$g015`!t/'Yf1!sI$f0O1O!#[r+0O3S2?g016!s4%2O3i2H1y!w<$Hi2I1x!s1$IS2@Q2;Q2=g016`S2A!#B`&=!yO':g017FS2B!tW$!s%%Sg017fS2CfZ!uW&g00PbS2D!tc&Z!uW%E!v6&Q2<g018IS2F!t'1z!sx':Q1Sf0!v;/G!to'Hg018nS2If4!vb'!t6+!w:&JO<OB!{d%Y!sE/Y!sE%KO<g019RS2L!xh0ZO1f4O2S2M!wz2!w},!t^'!t;+!wt+S2NQ!wr?2@Q2MQ1SQ2H!v0'1S2O!so,!w27Q!w,1Q2C!tv&Q2OQ!v[;2HQ2I!wP+Q2EO<!vI-J!v80KO<f3O4Q2Ng00:^S2Pf[O1!|o%Q1Yf[!vP%QQ!s?&!s0%e!sI/e!sI%RQ2Pf8!s?/8!uM%Pfa!s</a!sU%Sg00;CQ1UQ1VO2S2Tg00:BS2U!sM$UO!#G@%!sD$Q!s<&W!#3d&!#4M&V!sK'UO2S2WQ1jg00<G!s|%f1O3pB!#3r$J2Ha!yV$JS2XQ!sP$!sa'!s{/!sF$Y!wD,1mg00=KS2Zg00>7S2[g00>cS2\!{n%:9S2]!#hr$UL!s9&b!zp+^g00@5S2_!wd%g00A=S2`!sC%aO3Q!s@%2`O2S2bO3g00BES2cO2Q1cQ2Z!yl%dQ1;!s3$g00CQS2e!t>%CoS2fQ1:f2O2S2gf1Q!s5%3O2S2hO4S2ig00DkS2j!z>$g00EIS2kg00EmS2l!s;'FXS2mg00G7S2nQ2ng00GWS2og00H7S2pQ!sQ&Q2mQ!sG$Q!sB%[S2q!tX%NHS2r!u?$r!s7%LYS2s!uj$!t[$tg00IFS2u!s9$!~/,vO3S2wQ!sQ&2!s>+x!v$$cZS2y!sC%g00McS2z!sH+{O4g00JPS2|O7g00K0S2}Q2nO1Q!u#9Q!tz$!to%Q2t!s/'xQ!tS%~O3Q2yQ2{O4Q2|O7O8g00ON!sp,oO2S30g00P0f0f2Q2DQ1BQ1D!#;]&g00RVf0f!#@H&dg00SB!uN$Rf1O3O4S31i2K4__ffpB212Ki2L8__varmap!s8$Li2M5__wit!s5$Mi2N4__x1!zu$Ni2O4__x2!s4$Oi2P4__x!#\s$P!zn-!#4`&2Gf1O2!#;r$!s:&f1Q1Sf2!wH-32O2f3O3!{e-N!s+$O!s+$Pf0Q1Yfb!#9F$!#4|$fcO1f8O4i2Q7__arith!t|$Qi2R6__sat4!s6$Ri2S!s6%5!s6$Si2T5cstr3!s5$Ti2U!s5$2!s5$Ui2V!s5$1!s5$Vi2W!s5$!#dI$Wi2X4cstr!s4$Xi2Y3Hd!sA%YO4f2f1f0O5i2Z3HL!#PK$Zi2[3w''!s3$[i2\3o!s3&\i2]2Hd!s2$]!s+$2fOfNfMfLO?!#C]%d!#C]%cfX!#C]&WfVO2O3fcf\!#CF0!#?1'!#CK&fHQ1afT!s>&O2fVO4fH!#CB2g01;@fVfUO2g00b<S3!#=A&VfUO3S34g00a<S35Q3!#8k$!sG+WfVO3S36Q35Q36O1!u'&g!u'&ff[!u''ZfY!u'$f!#Eb2af`O4f_!#Eb3XfW!#Eb1LfKO3S37Q1afWfXO2fYO4Q37!#Eb9=!si$3S38g01;cS39Q1=fY!#Ay&!#NL,Z!#E%$xQ29fcO2S3:O!#IA&c!z3&O2S3;f]O2S3<!#FZ1Cfbf1f^f]Q1zf[!#NJ,!#CO+f]f0!{D%!uk%!s?$!#ZU9ifhO4fg!#ZU/!#vq+d!#A},cO3!#8|/!#Zo7!wV$l!wV&kf`!wV'_f^!wV$kfd!y[5]O1f3!y[+PQ1af3!s>&O2f^O4fP!w;3!t8&m!t8&lfa!t8'`f_!t8$l!u`3gffO4fe!xh4^f4!xh2RfQO3S3=Q1af4f^O2f_O4Q3=!tS3i2^3IH!#yb$^!s+$Ci2_3HL!s9%_!s+$!#jW$3!xs3YfY!xd+\!#?S+3>fbO2S3?!sC+b!#>v+3@f\O2S3A!y%4afZf]f\!#AV%!y%7\!y%$\!y%GhfgO4ffO3S3B!y+8c!y+-b!y+Lk!wr&j!wg$!wr$^f]!wr$jfc!y+5\O1f\!y++OQ1a!uW%\!y+$]O4fO!}A41Q2`Q!#KS-]!#?H$3Cf]!#FS/Yf]O1Q1RO2S3D!s5&O3!#FBB3CQ3D!#F&I!#NQ$]!#HP-!{6$S3EQ2`Q1R!s>'RO2OB!sT,3EO<Q2P!tn%!#Df&]!#D|&f!s</fO!#E:,2SQ2TQ2VQ2XQ!#CM%!#A~$!#Ay&!#AZ%!tQ$FQ!#AP%!#>rJu!ty'S3G!#>o%t!#>o%Q30Q3!#:[$K!#=c$!#=Z$!#=R$!vk'!#LB&RO2f0O!#j2$N!#<S$cO1O1!#<8&`!#<$$!#;b$`i2a!s6%!#<%$a!#;i$!#;`$!#;X$O4fffe!vj$!{5:ffeO4fdO3Q2`O3O2O5!{2,ff`!{2+ef_!#Xf-:fgfa!sC+!sO&!{/$n!{/&mfb!{/'af`O2O3S3HfmQ3B!#3h1_f_!#3h1SfRO3S3IQ1a!sD%f`O4Q3I!#9R9:fifcO3g00_0S3JQ1:fd!ss$tfqQ1Sfp!~;$jfV!#ly+!#3n&cfc!#3Q'fQ!#Kx'3Kf1!#a4,1Q1Yfk!|g$f!#\q,QQ1Rf2O2S3L!#kh%3Q1Yfm!sO$iO2!#3h/g!tS$g!#3hF8frO4fq!#9k9n!#3e,m!#3eF!sR$ofi!wh+w!wh&vfkO2S3M!wk%jfiO2O3fv!t]36fpO4foO!#8h2hfh!w~2\f[O3S3NQ1a!sD%fiO4Q3N!w~3!tn-Ci2b2H1!s2$bi2c2H!s>%c!#8l$i2d2H!s2%!#Bx$1Q1tfpQ1SfofdO2S3OfifU!xG5bfb!x,+eQ1Yfd!w\$e!xD-!s=$j!s=/!xD,fO!#q'&gQ1Yfl!sL$h!xA2f!xA$f!xAGlfqO4fp!xA:m!xA-l!xALnfhO3Q3JQ1=fi!tN$tfwQ3Mf0f\O4!u5&lQ!#[>$O2fmO2!vD3jfj!v,+m!u_+S3Pfm!vG-!s@$2!sj'!vG+!v$-l!v$$l!v$Grf7O4fv!v$:s!v$-r!#<&K{!{7&zfo!#3y&n!ty$3S3Qfz!tQ3of4O4!t9%!{70lfl!{72`f_O3S3RQ1a!sD%fmO4S3SQ3R!{:612C!zt%!{4%!zt-0Q1tfvQ1SfufjO2fif[!wh+k!zE,l!wh5i!#3O$x!x:+k!sP'S3TO2Q3T!wV7k!wV$k!wVGq!~<$u!wV:r!wV-q!wVF3J!u4$!#Rb$@Q!wD9n!wD%S3U!wG-f0Q!vv:012>!{M%Q2`!uD$!t#&3U!ws&3Rf0fmO4!sT&Gg01<?S3V!t,$_Q1zfkO1!#5C$Wg01<[S3XQ!#@0%!#ic'_!#d+$S3YQ3XO3g01=;S3Zf1!#81$[!u^%Q3Zf0!#i\$!s]'2!#>s$\!s]$!sL%S3]Q3[!sI,3!sj%^!sI-g01=S!#i|%0!#i|6!uA$H!s+$IS3_!t~&3]!w0$H!s+$IS3`f0Q1zflO1flQ2:Q3Zfl!s7&!#^[%!~3$!#C\%!s0$!#U;+aO2!#CZ+3ZQ1YQ2Ug01>6S3b!z,%l!#C$-!~|&c!t/&Q3a!#bGA!si+3cO<!#C?$l!#C%-!sw&dQ2Pfo!s?/o!s?%e!#C;B!#C1Ktg00M<S3fQ2w!#BxK2Uf0Q2G!{\$!#Bn'q!#Bn+!#Bd$!#BZ,!#BT'O3i2e1H!s5$e!#:<'3XQ3W!#7Z%!zX'!x$$O2!|?&1[f|!#4{%{fpO2S3g!#4~$ofn!#4~$hf{ft!|F1!#Iy$`Q1afmQ1z!#?g%nO4f`!|\9f?Q3Xf0O6!|Y'fsf_O4g01>XS3iQ1tQ3hQ3g!}b%!sK$!tE$f`O4g00_Nf|!sD&!x#'!wp6:Q1mQ2ZQ2[Q2\!vl$!#cs%Q1zQ2`O1O1S3jO2S3k!sG'aQ2bO3O3Q!#co13l!#Ht+e!sP$gf1g00DMS3m!u|$O4S3n!xy,k!xy9!y8?3Gg00IiS3oQ2x!y8&S3pQ!#at'!szXQ3o!#J%+S3qQ!#bkG!s^&!#J}'xO3S3r!sl+sO8O8!z|A!s+$OS3t!wQ'Q!#bM$2S3uQ3u!|w'Sf2f3O2S3vO2S3w!#7q'!#a&1S3xf0ftp+01@fifkO4!{f:X!x~A!s%$!x;5!s+%fQ1:f4O2S3yf2Q!xF-zf1Q2hO4!xM`!#fU+{O3S3{!w#$!#h,$!tB$|!v|+}!xa`!w{+3|O3S3~Q3og00L6!s<$!#P5$UO2Q17O3S40!#48&!#hqM3r!u9%41Q3oQ!si+S42!y+K!s+$Pi2f4__x!~p%f!wh0!#?~$!#;>$43!y7$4!#@<&!#u\$45Q!$TJ'SQ3v!#[j$WO2S46!y[;!s+$P!s+$fS47f0fuQ1YfsO1!yp'hfjO6!yp;O6f0!z6&^!#6U$!#6-%z!#6-%yfn!#D'&mflO2O3fy!#?b2nfmO4!#@c$!#Cl,_f^O3Q2`flO4O4eg01?3S48fkfkO2g01?SfkO1O6Q1_!s:+@8!s:%!v]$C!s+$!#]a$b!s+$dfof0f5f2f4f1O:!s:$e!sR-!sL%c!s^-dfjf0fPf7f>f<f5O!$J&$e!$KS%!#>^-!s/&i2g1!v:%g!sQ$^!t,-_!t#%fXf0fCfBfTf3O:i2h1!tR%hf0O1Q35Q38O1g01@]S49!#_`'XO2Q3?O2S4:Q3AfC!$[r$MS4;!#:e%4:!#_F-3A!s4$O2Q!sG+!#fG&YO2Q!#f=$!sU-<!s4%4;!yh&^Q!#[B'4<fd!yl'fdQ!#XK%2S4=f^O2O2!$6y/wf[fZ!#GB$!s^%!t6'49Q1wf\f[O2S4>!#Gb%_Q1Yf^!#OS&S4?f0!tS&!uI%>!tr/4?!uI5wf]!#_V$!$/o2`Q1Yf_O!#Us%!uS2aQ1Yf!#w}$4@fgO!#Pd/f!s[$a!uP1w!#a,$!#IJ+!#Ez-w!$0_/AQ1=f2!#zj$1000S4AQ2?!sR,!$0\,4B!#F=%4B!s^&3f2!#Ea,A9!$0_>!yK$F!s+$!$b|$=Q4A!~$$!$0R%f0f`f_f!$,,+`f_O3Q2LQ35!s8&af`O3S4C!z7%1!#^2$Y!#~>$!vA%3S4DO1S4Eg01A\S4FQ4CQ4D!#bTA!w%%aO!#E},!#g5$4G!wa%`!sA/!wQ&HO<O3f8O4S4IQ4EQ!$'s&fbfaO3S4J!to,!#u:%a!to%K!t\Cb!sZ'!tA+b!xT%!tt'4GO<S4Lf1O4Q4KQ2Pfc!#Fw-!{W&M!s?'!s0%m!sI/m!sI%NQ2Pfh!s?/h!s?%O!#<i-p-!$O;$:Q!#~l+!#<f0!#B/&!#<b,!s22!sI%!s8&f2Q3FO4!#<}bs!s+$zQ!#}Q&1O2Q!#}k&Q15O2!#:v'P!#<~Ag00c6S4Q!t<84PO6!sf'g01BES4R!sO7f4O6!#<-Ji2i4__p!#|l$i!w#,!xt$f0f!y?$S!s5&1!#|W$k!|x%f4!#;d?if0!#3A%3Pfs!#33'sQ1YfrO!#Yv,Yfi!zU%jO1f7f8O5!#;},!#8c$R!s+$U!s+$!#g9/!s+$Zi2j4Hjk!#{r$j!s+$E!#<E$!#91%0O1!#3P&xQ!#4j&DO3!$;]'3;fi!~P%Q!s2$O2Q!|[&P!|C%!zU'!#wW$4T!s?'!s0%lO1Q!#O_$g!sS/g!sS%U!{&91!#k}5i!#Im`rQ3o!$'e+S4V!yE,0W\S4W!yn9VQ!y_:5O6S4XO7!#BjN!y`4!#Bb&0!$'1%2Q4;Q44f4!#Yw/!#B74if0!s`&rQ!#Qa%2flO2!s5%kO1fl!yCV!y5:!#8x,211000!s'$!sR'!y[6=f^!y[4Kf`!y[+Kf`O2!#9'/^f]O3S4Y!#9'1^!{c%]!#7:$ZO1S4[Q4FQ4YQ4Z!#7HB^!sh'!#7H'!#>U$!#si/O3f5O4Q4[Q2Pf_!z_/_!z_%\!s?'!s0%i!sI/i!#4|$Pfd!s</d!s<%!{=K!#7C-hf3!#77,1Q2g!#L|h{Q3|O3!#QZ04]!#6n'!{b;XQ4]!{Gg43f0!{A$f4!xn$v!#q'$!{HJi!#;9'fo!#5j$nO1fofi!{H~!{H-!#7O&>!#n#$QQ!$#e$O2g00UmfiQ1SfhfcO2S4^fbfN!s6%]O2S4_Q1]!#Ev&`fI!{X0ZfYO3S4a!{X2!y1$!$D<&4bO1S4c!{X$aQ4b!{XC!$C5,!$B}0O3f1O4S4dQ4cQ!$Bd/!$Bn0!$B_$`!{4/!#B#%!#U=6!#U7,!#Z2D!#Xa-!sH:!#Yz+!#XHL!y{,1R!y{$3LQ!#X-<f0fkfpf\f?!#X$/!yPHQ!v\N4!#XdS!#BS,y!~Y%hO4S4f!~\gt!$AV+!#Bd,S4g!~q%!#VY,h!#^D`{!su$g!su+i!#3h+!#W[Q!s+$!#WS60!$58$!#W:%!#W7%!#W2Hf0!#~8$jO1!xt$[f=!#W+/!xt~!xt$3tQ3xf0fefpfZf\!z@V!#xQ$\!~b$Q!$Pc$fif^O2S4jQ!$T^%2S4k!$KW%012G!ztu!zRE!xf-!sH;h!y0c47!x='dO1!vq$Yf[!x=Ug008mQ19Q4`O2S4lg00e8!#7Y&mO6!w9/!#UB&!w<%dO2S4nQ!#O0&Q4j!zQ%4kQ4n!#:|$!wFn1!#>w:!#dc$!#e/,5O2!#?'-!#>~D!#>;9!#c$F|!#OE+!%7B+4oO2S4p!#?U%!#k$&Q3}!#d,,!tBW!#d6$3~!#dy'!toF~Q!tW'!#jt'!#@^Ufi2k4__x!%'&$k!w_3!#[J'3f4O!#Z%$44!#\A%!yF$!#e1$Q45!#OO&Q45f5O2Q43!#A=C!%3Q$k!#t@$!{Q$!#4q-8!#4oVlQ4mO6O<Q1tQ1[fiQ1\Q4_O1Q4`O3Q!#@S$O4g01Bi!#_`$g01CNS4qg01D2S4r!#_v%3ZfZf[O2Q1_!s8%O3Q1_!|K%Q1BQ4qQ4r!#_3%3Zf\!#^+$@Q!$8'4f1!#}v&IQ1af^!$7p>1Q4r!#^x%!#~6-_O1!#5_$sQ1D!#_523Y!#`<%r!#}Z%4t!#^d&r!$hh/3\!sO$!#_L&uQ4t!s@'^!s@-g01DL!#}iC!#_-1u!x8$!#_-'Q1zf`O1f_Q2:Q4r!s5+!y:+!#]h%!#}\+4vQ!#K]&!#D7+4rQ1YQ1Qg01DoS4w!sn&Q4v!#}HA!#^q'4HO<S4x!#dg$_O!#ME,!#Lp%yO<Q2LQ4r!$J2$!tm$!tj&!sJ+z!t`5Q4w!t3/!t-,4yO<!#^T$z!#VG0!#V8@!#V%0Q!#5k8!#E^D!#\-9!$#;AQ2y!#4z+!#\X+!#BtXt!#5p0!#rrHw!s[0!#GEQ4S!#]0'!$qC$2!#Av%2f3!$d>0!#GT0Q!#N8$Q!#RJ$f7f8!#@DTi2l2H!$E^$lO4O3!s0'!#V-&DQ4s!$%a1!{o&S4{Q!$%d'pQ1\Q3OO1Q1]fcfbO2O3S4|fofhQ!$%[5TQ1af`Q1z!#gK&}fbO4fT!$%^8S4~f:Q1D!$%a&1[fo!#st%nfc!#st&bfa!tD$50fnfg!t7&SQ1af!u+'O2fa!#<b$!$MR'zQ4}O1S51!t_$faO2S5!sk$!$M]+g01EQS54Q1Rg01EnS55!|p+!~f$a!~f056O2O2S57!s:/8Q!sf$Q!sa-!#j>%O2S59!$NRD51Q58!#3:@Q4}Q57!$Nv848Q!$Nv+!s8$!t^'!$s2%2!#5j-S5:g01FKS5;!#3&-!wu&Q56!#4kA!#k'/OBO<Q52Q59!tiE5:Q!tA1!sq0B!#5@'af`!#5@'!#nx,2S5<!#5@8!sm-!#6Y0f2O4Q5<!#UR%4J!#UF$4KO1S5=Q4FQ4JQ4KQ4LO3f9O4Q5=Q!#m$/!#m20!#l{+4Og01G2S5>!xe,f!tx%!#e1$5?!#?j%N!$oa%!s7$!z2%!wb&?O2S5@Q5?!$No'QQ5?Q1R!sO,@Q1RO3O2O2!yw0g!t8%h!yw%!sP$!tV-h!zx+i!zx/O2S5A!tc3A!tc3AO2S5BQ5A!tc/A!tc0B!tc9i!tE+j!tE1!tp%!#_x0!#]:0!$42?1zQ3jO1S5CO1O1S5DO2S5E!sO&!$4C+]!s+$^!sa&5CO2S5FO3Q2bO3S5G!$4^,!t9:5D!#=r$!su15EO3!s:&5F!$5N%S5H!ss45H!t+85EQ5G!$6$3!s$%!#W0A!s6&yf4!#Jn-f!#c:3!sE-!sQ1!#KAXg01GTS5I!sY9!#kS86O6!#=YEg01H8S5J!s7$!#Xa&4!$?%$5K!#X}&!#LA'!$~G$5LQ2v!w;%M!#Jb'Q!tm:!tR@5MQ3oQ3G!#L0HtQ2y!sS,!tC$!#S\B!#Ml8!tyW3GQ3fQ!vH%5KQ5LO3S5N!u/IxQ2yQ!sS+!vJ[N!vJ1!xf:7O6!v8H!#C{U5L!u>$K!#C{h5LQ3o!st,!#C{K!#EN/8!s$%!#QuR!s+$ii2m4__p!#<v$m!#5X54;Q1Nf!#Bv$:f0Q55f3Q32O2S5O!#72-O!#72,!$bi$!#71$!#7}/5f4f3O2S5P!sQ+2Q5P!sn/P!$cL$6!#7F$!sI$4f5!#|3,Q1Qf5f6!#8F'1Sf4!#7}+f5!$yl,!s+5!#SS<i!s+$m!$aJ'5!u9$!u/+Q!$&X$!#9@%n!#9@4!sE&!#nE$5f3f4f6f;f<O:!#GA,Si2n!$eI$!#TP$ni2o2z!#Gc$oi2p2H!s2%pi2q2z!#G;$qi2r2H!s2%!$zG$!#o,@lO4Q53Q3!%94$zQ1afaQ1z!#|v%5QO1S5R!sB$@Q1[fr!#FP%qff!#FP&efdO2O3fq!$\u4kO4fj!$;F1WfVO3f0fd!$SH+Q!$I|$1[fq!t,&pfe!t,'dfc!#GW$S!s?%k!$e4+@Q5Sfpf!%au%fUQ5QfcO4O4f7!%M7&5Sfp!tf3kfjO4!$c$$!tf-VfUO3Q5R!sh%e!v#$fbO2f0!#Xn%l!s+$^!s2'012e!$:x$Zf]f^!#VI'4sQ3XQ3_Q!$S4&!#TO'3Z!#IZ,!$S4%_O1Q4v!$Rx6Q3b!#RM-!#TB,4x!#E9$3Zf_!#{K$!sq+!#E9+T!sxD!#E911O4Q5T!#SS~!#SS9!#RFCf!#RFS!s[%!#`t&!#RDO2U!$Yh%2Uf1Q3!#_A7!#R2$i!#F='f8!#QH%!#y:R!#R&63X!#R&-4{Q4~f:!$SH,!#PG$fSO4!|E&4|Q1Sfo!$`y%U!{^%!#R3$fTO4f!$FI2!zz-n2002!%l0$!#zT0i2s2b!#zZ$s!s+$>i2t3Hc'!s3$!%27$]i2u3Hj!%h9$uf0O1i2v1sn200112v!sw%12h1112G!sX$v!tT-b!s+$e!s+$c!s2'!$F&+!$E`<!sR$Di2w3HW!%/r$!%j<$D!sYC!sL$!$F&&!sRAEi2x3Hf!t,%!%E#$d!sY?012;i2y3vs!sY%yi2z2v!s2%z!s_&!%lP%1!%lP2!sK$?!s+$@!s+$A!s+$B!s+$!$H/$!u1%!%k|Si2{2I!$`b${i2|2L!t_%|!s+$!u+%1!tk%i2}1p!x#&}01!to+!%F%$gf0O!t3%:i2~2S!wi%~i303mempB0130o").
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
  intros F mem mem' Sb L. induction L as [|[o' w'] L' IH]; intros vs size o w v j k Hf HL HW Hk Hag HF Hc HS HSz.
  - destruct vs; [| destruct Hf]. cbn. destruct (Nat.leb j k); exact I.
  - destruct vs as [|v' vs']; [destruct Hf|]. destruct Hf as [Hc0 Hf'].
    cbn [layout_others_disjoint] in HL. apply andb_prop in HL as [HL HL'].
    cbn [layout_within] in HW. apply andb_prop in HW as [HW HW']. apply andb_prop in HW as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    assert (IH' := IH vs' size o w v (Datatypes.S j) k Hf' HL' HW'
                     (fun d Hd o'' w'' HL0 => Hk (Datatypes.S d) ltac:(lia) o'' w'' HL0) Hag HF Hc HS HSz).
    destruct (Nat.eq_dec j k) as [<-|Hjk].
    + destruct (Hk 0%nat ltac:(lia) o' w' eq_refl) as [-> ->].
      rewrite Nat.leb_refl, Nat.sub_diag. cbn [list_upd].
      replace (Nat.leb (Datatypes.S j) j) with false in IH' by (symmetry; apply Nat.leb_gt; lia).
      split; [exact Hc | exact IH'].
    + assert (Hd : o + Z.of_nat w <= o' \/ o' + Z.of_nat w' <= o).
      { apply orb_prop in HL as [HL|HL]; [apply orb_prop in HL as [HL|HL]|].
        - apply Nat.eqb_eq in HL. lia.
        - apply Z.leb_le in HL. lia.
        - apply Z.leb_le in HL. lia. }
      assert (Hc' : cell mem' (Sb + o') w' v').
      { apply (cell_agree_out F mem mem' _ w' _ Hag); [| lia | lia | exact Hc0].
        intros x Hx Hin. specialize (HF x Hin ltac:(lia)). lia. }
      destruct (Nat.leb_spec j k).
      * replace (Nat.leb (Datatypes.S j) k) with true in IH' by (symmetry; apply Nat.leb_le; lia).
        replace (k - j)%nat with (Datatypes.S (k - Datatypes.S j)) by lia. cbn [list_upd].
        split; [exact Hc' | exact IH'].
      * replace (Nat.leb (Datatypes.S j) k) with false in IH' by (symmetry; apply Nat.leb_gt; lia).
        split; [exact Hc' | exact IH'].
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
