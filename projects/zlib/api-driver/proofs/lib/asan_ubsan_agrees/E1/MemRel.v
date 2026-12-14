(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_MemRel () := KReplay.lz_vm "##MaI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf23nat00C;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2E16MemRel3FXG8WithSegs5cellsC56Stdlib6ZArith6BinInt1Z2le!sB<6of_nat!u#25Logic3and!w:@Z01!tC>t!sB<3add!sC=mul!sC=pow!t_@2!sa34Znat5Nat2Z9is_nonneg!t-<>pow_po!sN'!v584True00!sj<:pow!sf&K!xv;4list02I4!sj&9micromega:ZM!s1';!t#%!y7$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK2K!{a@!sEB1!t5K7!v+N1!wLB1I!sFA!w@76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x%8!t|34K!t|L!su77EnvRing5PExpr!yCF3Op203K!uOA!y5=!#8;&2!uQF!t~F7!sIE2!uII5!#:cF!t`F3!sIE5!yL<8B!ur&!sH6!}A-CZ!sT$Checker_soundK!#6U62eq!}A?bool!#:'-!sF81I!t$;0!ttA=!tt0!sR6!}M&4fin!#:Y<8eqb_spec!u=<7reflect!#95=3eqb!#>_r4cellC8!s{Z7CatExec6wbytesC9!tk]:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tU%!xY78eq_ind_r!v`s?cell_write_same!}_D!#:G%!|q?3Pol!~Q8!sG0!shD1!v$83not!{-+!yz&:!s,%_dec;Z_lt_le_d!zl46Specif7sum!}'%!|c9or!}E4!s@,!#8\F7!#5CH!~295False!tP>2!xps@!xp-other!uYF6C!#9R;length!}JdD!sn%_!|%0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition franges : Type := list (Z * Z).

Fixpoint in_franges (F : franges) (x : Z) : Prop :=
  match F with
  | [] => False
  | (lo, n) :: F' => (lo <= x < lo + n) \/ in_franges F' x
  end.

(* [comment removed for export] *)
Definition disj_franges (F : franges) (a n : Z) : Prop :=
  forall x, a <= x < a + n -> ~ in_franges F x.

(* [comment removed for export] *)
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

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Definition cells (mem : word -> option byte) (P : Z) (stride : Z) (w : nat) (n : Z) (f : Z -> Z) : Prop :=
  forall i, 0 <= i < n -> cell mem (P + stride * i) w (f i).

(* [comment removed for export] *)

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

(* [comment removed for export] *)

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
  intros mem P st w n f b bs Hc Hw HP HPn Hb Hbn Hd i Hi.
  assert (st * i + st <= st * n) by nia. assert (0 <= st * i) by nia.
  apply cell_write_other; try nia. exact (Hc i Hi).
Qed.

(* [comment removed for export] *)
Lemma cells_write_cell : forall mem P st w n f k v,
  cells mem P st w n f -> Z.of_nat w <= st -> 0 <= k < n ->
  0 <= P -> P + st * n <= 2 ^ 64 ->
  cells (wbytes mem (zw (P + st * k)) (Z_to_le_bytes w v)) P st w n
        (fun i => if Z.eqb i k then v else f i).
Proof.
  ltac2:(KReplay.run1z (kr_t_MemRel ()) [] "#&Bsp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;Q10Q11Q!sD%S18O1pB1000g002]S19Q19g003;S1:Q!s4$Q19!sH%Q!sC+ZS1;f7f6f5f4f3f2O6g0050S1<g005LS1=f5O1f6O2g005lS1>Q!sA$6GS1?f3O2S1@g006eS1Af3f5O2O2Q1<Q1?f9O2S1B!sU%7AS1Cf:g007^S1Df9f7O2!sz$8;g008XS1E!ut$!ul&FQ1EQ!ud%GO2S1HO2!u&$>!t&&0O2S1IQ1Af0f9!sp&96S1Jf;O1!sJ%Q1=f;O1!sA%[Q1FQ!sq%KQ1A!sE$F!tx'!s?$!s<'HO2!vB%!s+%S1L!sK'FO2S1Mg00:CS1Ng00:_!s|%f1O3pB0000i202HapB0120S1OQ1MQ1N!sf'!t$+S1PpB1!sI$Q!uI,4O2S1RQ1Af4f=!ti&CQ1Df@f5O2f@O2!s3%>O2O2f3!s\&6O2S1SQ1Af7f@O2S1T!sx,?O2S1UQ1Af?fA!sx/D!wb%VfDO2S1W!s9%B!s~$;!sb&AO2S1XQ1AfB!sL%Y!yY+!yP%;CS1Zg00;cS1[g00<OS1\g00=;S1]!sI%=dS1^!s1%>MS1_!s1%?6S1`Q!s%'g00?US1a!xe%bO1S1cO1S1dO2S1eQ!s[$Q1aO2S1fO3S1gQ!t+$Q!t#'@4S1h!s7$EQ!|X4!s%~!s%f6!~3%!s$~!s$2S1iO1S1jO1S1kO1O2S1l!vg%!w-'cO2S1m!s4'bO2S1nO3O3S1o!sO'!sX2`Q!x&$2S1pQ!sR%O3O3g00@]S1q!}3$AIS1rQ1[O1!s?$AiS1s!s5$g00BIS1t!so$t!x>%BgS1uQ19!{u%vf2g00CES1wQ19O1O4S1xf1Q!sI%3O2S1yO4g00CcS1z!sI$g00DAS1{g00DeS1|!s;'EPS1}g00EoS1~Q1~g00FOS20Q1{Q!sL&Q1}Q!sB$Q20g00FoS21!sB:GSS22!u$%H>S23!u9$?O2S24g00HaS25Q!s<&FO2S26!tt$IHS27O7g00IhS28Q1~O1!tN=JJ!s?7O5Q!s`'!tl9Q!tg$Q24Q25g00Jn!s4$6Q17O3S29O4Q27O7O8O8S2:Q!tTA!t1IKQS2;!ub$4O2S2<!t1&S2=!t,a!sz%!#8c%2S2>g00L4S2?!sA%g00L[S2@!sF+A!tG+B!tGa<Q25!tM'3O2S2C!t$&!wAHg00M@S2D!s1&cS2E!s|$CQ2>O3S2FQ2CO3S2G!t4$!sB+AO3S2H!u9+IO8S2JO8O8O8g00NF!t?+20O2S2Kg00Nhf0!|0$OZg00P4S2Lg00PTS2M!}0$Q4S2NQ!s;$QNf0f2O2Q2MO3dg00R!#>R$?f1O3O4S2Oi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7S2P!tG$!s%+MQ1P!#;^%2QQ!#;H$3!~]$2RQ1<f6f3!#:Z-4f5O2S2S!sH%T!s9%6O2S2UO2S2V!#=S-!s+2124!s+$5!s+$6!s+$7S2Wf0Q1=fGO1fFf=fHf9f;f5fAO8i287__arith!uk$8i292H!u[%9i2:2H!uu%:f1f0O2n20010!s#$12!s/&i2;2H0!sL$;i2<1H!s1$<!sW?=6__sat0!tA$=i2>!s6%1!s6$>i2?4cstr!s4$?!v6,<f1O2f<!#>d$<f:!#Bg$Jf<O!#AF,<O1O2Q1KQ1LQ1OQ!#?e-5O2Q1Af5f>!#AM+DfAf6O2O2f4!sL&7O2S2XQ1Af8!#?9$!se'@O2S2YQ1Af@fBO2S2Z!sk,Ef:O2S2[O2f<!sU&!sI$\Q1AfCfE!#Cb%!s%%ZQ1[Q1\!#=}&!#>-'!#9w4nQ1pO3O3S2]O3O3Q1qO2Q!#9`'Q!#9[%!#9P$!#9$%2O2S2^f1Q1yO4Q!#9$%!#3&;!#5teQ!#4C,_!sug>!su+`!suaA!su$!#5/O!tR'F!tR+a!#4N$O8Q2KQ2O!#3A$!#35$!#3+$!~|%!~t%!~l%S2b!x\,2QQ1@!s%$<f5!~F+?Q2SO2S2c!~&MS2d!}|%HO1f>fI!}z$6fBO7!}o'@2H!t\%@!}u%!}8=!~1%!}i%!sL?212=!}J%!}B-!{W$=f2!}5'=!}5/=!}58SQ1Af6f?!#5<-Bf>O2fB!~+%Bf@!};$5!|K&8O2S2eQ1Af9!sI%>Q!#Hy$AfC!sk/F!|u%ffFO2S2g!s9%DO2S2hO2f=!st&!sY$AfDfFO2Q2PQ!#5f&IO1fHfFfJ!vj$1fCO8!vj'A2H!xB%A!vp%!vjB9!#5{B!#50&B!#5@$!yR%B!#582>f:O2!#4M$Df>f<!w%'>!w%/>!w%72XQ1T!we,Cf?!vn$6Q1BQ1Af:!uz%>Q2\Q1Y!sN,GfCO2S2iO2f!#5=&D!vK%EfGO2Q2bQ!z5'JO1fGfK!vI$2fD!z5,C2H!{_%C!vO%!vIB!z[F212Bi2D!vI%3!s6$D!z?3?f;!#Rs%RYf5f<!s1$S;S2jQ2NQ19!s:$3g00S^S2k!sH%O2Q2kf6f=O2Q2LQ!sQ+7f>!sQ$T;S2lg00UPS2mfFg00VXS2nQ1CfEQ1DfD!#8R$oO2O1g00WbS2p!w1&3!sK&VO2fCQ2LQ19f1f?fAf9O1n!uZ'20000O4f1!tG&8f?O3S2qg00X_S2rQ19f@Q1!#U\$!#UR%C!#Vn'!{X&1O2!{/%hO!#:e,G!}G&2lQ2mfJQ!u,%IQ1DfHfDO2O2O1Q2p!x`%!t}%!sC&3!y@$GfCO!#3v$;!s+$<i2E2Hi!s2$Ei2F1i!w~$F!y[$YQ2Z!tc/EfAO2S2s!#;/$DfE!u+-?Q2f!wc$Y=fIQ1CfHQ!z-$FfBQ1JfF!{A/F!#Fd$t!#=V8!~B$uQ1AfFfHO2S2v!s`'CfLQ1DfKfGO2S2wO2S2x!#3T,!sS$yQ1AfIfKO2S2z!s{,JO2S2{Q1AfJfLO2S2|!s{,PQ1DfO!sY%}O2S2~O2fF!s_&LO2S30Q1AfMfOO2S31Q!#C{/!#=|1!#=p/g00Z]S3!#Gq%[FS3!#M_$3g00[g!s<%\HS34!s<$E!#Iu%Q13Q!s9&?O2O4S35O3O2S36!#Qa,dO1S37O2S38O3S39O3!tP1!#VH'j!w2$3:!s?&!t[$Q35O2S3;Q1m!#?V$!s`-!sP,;!#?|%!sE=fO3S3<!tI;2@!tL$S3=!tQ%>!#Sv3`Q37O1S3?O1S3@O2S3A!s{$!sx3!#A_'e!u$$S3B!td;1m!uJ7!#BH/!sE?pQ3A!sE%!s}2f!uc&C!#Un&!s$/!#C6@!#C+$!#CA$vf3Q!#UW'O4S3D!#CA~!#CA+!#NY$>!#NY$3E!#A+&3F!t'D!#CqaD!ve$E!#P>$3G!t[1;!s/$@!#Rw'!y<$HO3S3I!tp+J!tNC!u:F!tpE2CQ3IO3S3K!tp$!#VY&S3L!wDg!#Eq&S3M!#EtO!ti+EO3S3N!sl+O!#F&&!#F0R!s+$7!zH$!#F6-!#9R&2f3O2S3PO2Q1RQ2V!s@,5f6O2S3QO2S3R!#8^$f5Q1Df6f8!#8P$HO2Q1S!#6R+7Q1Df8f9O2S3SO2!#hY0!s+D!#R>7f0fQfOfSfTf9fCf6f=f<fIfJO;!#@1&G2H!uZ%G!#@7$!#@1A!#CzE212Di2H!#@1$4!s6$H!#@1&!#:s$!#:d42uQ!#:Q%CQ2x!#B2%!vB&f5Q2yQ!#:7$2{Q!#9|%CQ2~Q1=fN!sN,FQ30Q!#9b2!#9e9!#6X43@O1S3TO2S3U!#61%V!#8p;2!}:$iO1S3WO1S3X!tT%!t%%U!#5O%Y!#62:3AQ!#9y$Z!sH>!#9?5!#7{/pO3S3[!sg<8Q1e!sg>m!tr&\!#8E=38O3O3S3]!sH&2]!sK,3CO3S3^O3S3_!#8&P!#fA$!#TE,5!#o7$!#fb'3`!#TLg=!#5\d!#6Hf!#5eD!#58,!#6/W<!#Uq03a!#6/I!#9^$NQ2<O3S3b!#7l/O8S3c!#61`i2I4__x!s:%I!x]$!#6B1R!#6'+!#a%$3d!#G?$!#`g&7O2S3eO2Q!#6?29O2S3f!#6B/f:f8O2S3g!~|&1Cf8Q1Df9!#^K$S3hf;O2S3i!#x33!#6^^!s+$If0fQQ1=fRO1!#6k';fC!#6k&fLO!#V%$8!#6gt!#6]-O!w@%;!s+$<!s+$Ef9f0f8f7f6O9i2J1e!s=$Jf0O1g00\iQ2q!s0$]Bf9f@O2g00]iS3j!#V^$@!wV$f@!#|T$Q!s=%:!#yE%fAf:!sW$^IS3k!w='DfF!w/%l!#NH$f!xA&gQ3lO2O2f0Q1Af;fB!sa%c!s^,Gf<O2S3m!#Sd$iO2S3n!#89&i!s;$3mO2S3o!#9=<!#{6&HO2S3p!t%,Kf@O2S3qfKO2Q2w!#U%$!#z~%KO2S3r!#9S21DfOfDO2S3sfOO2Q2}!#9W=!#LA:!#z9~!#z9}!s%5kO1S3t!#yXB!s$~!s$%2S3u!#:~&!#NR$!#P&$4Q!#OU$Q3;!#;94!wK~!wK~!wK5!#Ik%!s%~!s%~!u6%3=!xSF!s$~!s$~!s$JS3v!s/$!#DZ';!#U1/1`Q3TO1S3wO1S3xO1S3yO2S3z!{=~!{=~!{=D!{:~!{:~!{:,3X!x_C!s$~!s$$S3{!sKE!s$~1S3|!#7@$}!zX'!{62yO1S3~O1S40O1S41O2S42Q3zO3S4!{<<!#5C~!#5C~!#5C-!w_~!w_G!s$&2S44!w`040O2S45!#ak7!#;r~!#;r~!#;r2!zR$!s$~!s$H2S46!#85&z!#dS'!#7j~!#7j~!#7j~!#7j~!#7jC2@!u9~!u9~!u9'2@Q3W!zMF!s$~!s$~!s$~!s$r2!~J-U!~J4!#bN13xO2S47Q42!sP5!#LQ&47!#a\$48!sH>!#`s6!#3]&3{!#44$9!sU-fO3S4:!#8F~!#8F~!#8FB!s%~!s%~!s%&3=O1S4;!z%F!s$~S4<!sKE!s$~1S4!#{A$4!|?2wO2S4?!#z%6!{F,?!{F&@!|?5!#k13!#F-13?O2S4A!}q8!sP'4!#k}%4B!sH>1eO3S4C!tr3!uD'38!#|<7!#Fv,!wG&2S4D!sZ-!uN$E!~g;1e!#?F64>Q!#~434DQ1g!#37;v!#4v,1m!v'$S4F!#34~!#34~!#34B4!#W5~!#W5J2Q!#q:3!#De'1n!xg&GO!$&=&!#IC+p!sB&HO3!s$S!#qWA!$&V&2!#qW%6O2O4f1Q3`O4S4I!#qR~!#qR&!$T2Cg00_=S4J!#p>U>g00_aS4K!$H,+O6!$$Bf!$T,'4L!$&>fHQ2CO3!$U=/3HO3S4M!t6+N!t6Da!tXaGQ25Q!t?+!srD`!ung!$ZW&!$Z:&1O2S4OQ4M!v'&9!t\K!wyE4O!vi+P!suaAQ2?Q3!xp,Q!suD!$2D+!$ZG&!s$7!#vtR!#vl$i2K4__x!s:%K!vn$!#v}62R!$Ac%4f5O3g00`HS4R!#uH$!#wB%2UO!$?s,5f7O2!$UC$Df5f9O2S4SO!$Aa,6f7O2S4T!s[/7f8O2S4Uf7!s^%7f;O2S4VO2Q1B!#w~%>!#wQ$=!$/?,UQ1Af=!$LG'?f>O2S4W!#t>$!$oI/>f?!$IQ-@!$/aS!#xSg!s+$Kf0fT!#x[-HfSf9f;f<f?fCfDfEfFf6fIfJf1f2fLOD!#xg~!#xg'3i2L1l!s_$Lf0O1Q1<fBf;O2g00`eQ3nQ!#vTA!#vK'2wfKO2Q3q!#vB&!#v942}fOO2Q3s!#v0:!$0^7UQ4A!#;N'3V!#?X0lQ!#BR31lQ!#BD31lQ!#;q$!s:/pQ3U!#<,'1lQ!#;w2!#;S:!$>f~!$>f$>!$[%/!srC!#;2WAQ4K!$+J+!#;,D!#:XD!#9jD!#5RE!v5C!#6I,!#9jM2I!#6<bQ1!#5z1<!$=7$!#5}'3O3Q!#5x11D!%$H/CQ2Uf4O2Q3eO2Q1A!#5U$!s/%9O2Q2e!sM&3S!#5n$XQ1Df8!$,|$!#4@jf0fQfHfOfSf9f<f?fEfFf5f1f2O<!#3w~!#3w+!#3r+i2M1s!s]$12M00021112L!s'$!sS$MQ!$+k%WQ2o!vc,o!$X|$V!$W0%a?fGQ1CfFQ2[O2fDfBf:O1!s8&sO2Q2p!$VB%4Yf?f:!w2$1JfDO!$Rb,D!#?2$Z!$Rb8=O2S4[!#9l$FO2S4\!s`'CfJQ1DfI!%%t$S4]!$hZ$UQ1Af@fIO2S4^Q1>Q!$Rg$HfJO2S4_!sd,NQ1DfM!%%Z$S4`O2fDQ!$Rw$KfMO2S4a!z701!$,%=!#pk&4!#AN%b!#I|%c!#J`0?Q4b!#5K+e!s4$S4d!#5F'S4e!t/&!s/5!$S_9!$&Q/!#Bz%!$&V%S4fQ4?O!#R43!s`'4f!$?3?4!$OP$O3S4g!#Px8!#D9/h!t^'6!uM$!#QT:3t!sU%i!sU,!#UA%~O2!t<%j!u_:;!uD@3;!uD:!$TE<4;!tZ%kQ4cO3S4l!wt1iQ4!v;=?!t[7!uL+4?!$CP$4m!sH;3U!sg$S4n!sH<8!t1:4d!sY;1pQ45!vc%o!u-91p!$EX&3^O3!s$C!#<s1!s;'!#<y%!#Q&~!#Q&'g00b`S4p!sd83J!$ACGI!$S{$4qQ25Q!$UJ'O7S4r!#=u|!#;q'O6S4s!#M+e!$Ua+4t!su`!u~%!$V{'4OO3S4u!t'+v!t'C!$Vfa!$XJ$!t?-w!v;aAQ2?!#PA-x!suD!$Zhf2CQ4u!#RY1S4y!vZD!$J4`3H!uc2z!yog!#R~+{!u6D!#W`+3OO8S4|O8!s$=!#S,X!s+$!#R}<!$Ek'3df3O2S4}!#Cs$6O2S4~!#@9'4~f3O2Q3dO2O2S50!$p3'7!#D[,S5!#?n'Df5f8O2S5!sU$3!t2'ff6!#Qx$6f:O2S54O2S5!$k,%Q4UO2S56Q1<Q!#D_&<O2S57O2S58!$G|$=O2S59!#@[%;O2S5:!t&%f:Q1Df;!$tf$Q1HO2S5;Q5:!#@M$AO2S5<Q1X!$Ha$?O2S5=!#@J+!u#$!sL$O2S5>!#S`{!s+%!#SfFOfMQ1=fPO1fFfQfR!#Sf%=fAfBfCfDf5f6fGfHf1f2fJOES5?!#Fr$i2N2H!xi%N!#F~$!#FxA!$vtE212Hi2O!$]C$5!s6$!zE%?!#ET&!#EE44[Q!#E2%CQ4]!%#^%O2S5@!$\v$<Q1UQ!#E$'!#Dw%CQ4`Q1=fL!sQ%A!sQ%DQ2{Q!#DmL4b!#Rk%!s:28O3S5B!s=31pO3S5CQ4c!#=;,S5D!t&&!s/+!#D_;6!#nT7bQ45!s:23>Q5!#U7+5C!s/&!#FT1!#AJ+2!#D~@5!#q}6!sE08!sE7!#AX31lQ!#q&3!$_&-!#A9$!sE=7O3S5E!#Az4!$_]7g!sp<pQ!$CG6!sE/!uE&!s?2f!s^&!s$C!xF&F!xF'F!#Bg~!#BgDQ!#AcE!#@uC!#@HD!#?ef!#?8D!#>cf!#>'f!#=VD!#=%,!$`I2!#<Z~!#<Z%50Q51Q53Q55Q56Q58Q59Q5:Q!#:G$!#:>$!#:5%CQ5>!%4$$!%Wz+5G!#:/~!#:/>Q!#9T&!#9Nt!#9DR!#WP-E!#=F$!#9E;!#W>-I!sR%I!#9FN4:!#7g0AQ47!#41+n!s4$!#3b,J!#3b&J!#3b-!#3^~!#3^6!#MyU4OQ!#xw0S5K!#3>d!$m/D!#tkF!#LG'5!#yf`4O!#tk05!#3TC!$nSO!#I06!#3Jw!%9$&4!#e{-2!$gH&3Qf5O2S5NQ5!%5V+54!#er$;f:!#IF&!$|5&;O2S5O!#3m%!#f5$!%LH$!|N,!#G~%<O2!#sye!#FyFFfO!#Fy&M!#Fy'!#Fw&5fGfHfJO@!#4>~!#4>'2rQ1:fDQ1!#K'%Q1CfGQ2fO2S5PQ1=f0!#F#$Q!v^$i2P1n!t4$P!#G>H5H!#G>,R!#G>?5I!#G>,S!#G>W36Q1!#_#+!#G0'!#E_:47!$V~$5T!s=3!#Cy$U!s]'8Q5E!#BJ7V!#5f&!s/4!#I$2!#ct-!$Cs-!#cC1!sN/!#D\5!sm07!sE7!%:,3!sY/!#H<5!sE0!%#Q=4f!t?7!sE/!#H[8!sE+!t'0!#gG14k!#JV-!s:&iQ5!#xg+!#eA4!s/&2!#JB64iQ5T!tZ55!#MJ3iQ!$G|3!#Le+8!uI74i!#Jj44iQ!#J=,4o!#dYG!s$,!#dc~!#dcIQ!#d^9!#]nE4u!#d[$5W!#d[/Q4w!#xCD!#<r~!#<r+!#<Ea!uO&I!#zgI!#<dD!$3jD!%+[f!$4%O!#JH~!#JH9!$~i-3f7O2S5X!#_g'Q1<Q4}Q5XO2!#}L'8f5!#>O-!%+:&Q4Tf6O2Q!%+6$!#_L$V!#`c'5!#}M$!#>?$Af=f<O2Q4W!#>a%!#>7%>!$3u+!#_4$>!%%$$UQ!#KV~!#KV@!#>d:!#^_=!#>n~!#>n&g00cDQ18Q4YO2S5Yg00cd!#}H%5ZO6!#?6-!xP,CfGQ3lO2S5[Q1=fEO1O2Q5P!wl%5QQ5[!#BW$!#?>F!s|%5@Q5H!sf&RQ4]O2!#??6!sR&AQ5I!sR&SQ4`!sR$!#_XR?!$Lt$5!s=41nO3Q4m!#7o,!sf15!%>o3!$QN3!#9i+U!#<4?3U!#^n?3U!#=X9!%?$@!#_I7!$OT-!#xh:n!#aM0!%=v'!sN5!u+&!%=y4O!#;I:!#;Eo!#\wEt!#:#d!#\3E!#[Ge!#p^,!#=JV!%=6$3K!#:k'!#{TEKQ2<!#tg$!%Lw'!%~9$!#8r~Q!#qm,Pf2O2Q1Df2!#Oa$]!#8,+]!sA$3PO!#Or+4~O2!#P=%5NQ!$En'Cf5!#P5%!%>&%3g!t1&3i!%=|,<!#Y;$^!t1,^f;O2Q3hO2!%>-r!#88'!#oq5<fAfCfD!#Or%>!#Or~!#Or'5YQ5ZO6!$8j%@i2Q3Hn!%>$$Q!$7i$R1bi2S1rn10212R12S!$7p&J1112P!s_$R!s+$S!s+$9!s+$:!s+$!%P:$!%?7%!s+$FQ1;Q2mf<!%dz%;Q1Df:!%x|$!%dz$9f5O2O3f;f:f9f8!y1$L!s+$kf0f7O2f6f8f0!%g#2!t+%O6ei2T3HP!#Qi$Ti2U2HP!s2$Ui2V2Hk!s2$Vi2W2Hw!s2$Wi2X2Hc!s2$Xi2Y1v!s1$Yi2Z1!sT%Zi2[1f!s1$[!s+$Pi2\1!sd%\i2]2st!s2$]i2^1!t;%^i2_3mem!s3$_o").
Qed.

(* [comment removed for export] *)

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

(* [comment removed for export] *)
Lemma bytes_read : forall mem P n f i,
  cells mem P 1 1 n f -> 0 <= i < n -> 0 <= f i < 256 ->
  exists bs, rdn segs mem (zw (P + i)) 1 = Some bs /\ bytes_le_to_Z bs = f i.
Proof.
  intros mem P n f i Hc Hi Hf.
  replace (P + i) with (P + 1 * i) by lia.
  apply (cells_read_small mem P 1 1 n f i Hc Hi). cbn. lia.
Qed.

(* [comment removed for export] *)
Lemma u16_read : forall mem P n f i,
  cells mem P 2 2 n f -> 0 <= i < n -> 0 <= f i < 65536 ->
  exists bs, rdn segs mem (zw (P + i * 2)) 2 = Some bs /\ bytes_le_to_Z bs = f i.
Proof.
  intros mem P n f i Hc Hi Hf.
  replace (P + i * 2) with (P + 2 * i) by lia.
  apply (cells_read_small mem P 2 2 n f i Hc Hi). cbn. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Lemma fields_write_field_aux : forall mem Sb L vs size (o : Z) (w : nat) v (j k : nat),
  fields mem Sb L vs ->
  layout_others_disjoint L k o w j = true ->
  layout_within L size = true ->
  (forall d, (j + d)%nat = k -> forall o' w', nth_error L d = Some (o', w') -> o' = o /\ w' = w) ->
  0 <= Sb -> Sb + size <= 2 ^ 64 -> 0 <= o -> o + Z.of_nat w <= size ->
  fields (wbytes mem (zw (Sb + o)) (Z_to_le_bytes w v)) Sb L
         (if Nat.leb j k then list_upd vs (k - j) v else vs).
Proof.
  intros mem Sb L. induction L as [|[o' w'] L' IH]; intros vs size o w v j k Hf HL HW Hk HS HSz Ho How.
  - destruct vs; [| destruct Hf]. cbn. destruct (Nat.leb j k); exact I.
  - destruct vs as [|v' vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    cbn [layout_others_disjoint] in HL. apply andb_prop in HL as [HL HL'].
    cbn [layout_within] in HW. apply andb_prop in HW as [HW HW']. apply andb_prop in HW as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    assert (IH' := IH vs' size o w v (Datatypes.S j) k Hf' HL' HW'
                     (fun d Hd o'' w'' HL0 => Hk (Datatypes.S d) ltac:(lia) o'' w'' HL0) HS HSz Ho How).
    destruct (Nat.eq_dec j k) as [<-|Hjk].
    + destruct (Hk 0%nat ltac:(lia) o' w' eq_refl) as [-> ->].
      rewrite Nat.leb_refl, Nat.sub_diag. cbn [list_upd].
      replace (Nat.leb (Datatypes.S j) j) with false in IH' by (symmetry; apply Nat.leb_gt; lia).
      split; [apply cell_write_same; lia | exact IH'].
    + assert (Hd : o + Z.of_nat w <= o' \/ o' + Z.of_nat w' <= o).
      { apply orb_prop in HL as [HL|HL]; [apply orb_prop in HL as [HL|HL]|].
        - apply Nat.eqb_eq in HL. lia.
        - apply Z.leb_le in HL. lia.
        - apply Z.leb_le in HL. lia. }
      assert (Hc' : cell (wbytes mem (zw (Sb + o)) (Z_to_le_bytes w v)) (Sb + o') w' v').
      { apply cell_write_other; rewrite ?length_Z_to_le_bytes; try lia. exact Hc. }
      destruct (Nat.leb_spec j k).
      * replace (Nat.leb (Datatypes.S j) k) with true in IH' by (symmetry; apply Nat.leb_le; lia).
        replace (k - j)%nat with (Datatypes.S (k - Datatypes.S j)) by lia. cbn [list_upd].
        split; [exact Hc' | exact IH'].
      * replace (Nat.leb (Datatypes.S j) k) with false in IH' by (symmetry; apply Nat.leb_gt; lia).
        split; [exact Hc' | exact IH'].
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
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
          (* [comment removed for export] *)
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
