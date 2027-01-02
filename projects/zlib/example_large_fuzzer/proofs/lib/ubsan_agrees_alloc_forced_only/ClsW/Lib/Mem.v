(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.ClsW.Lib Require Import PropExec MState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Mem () := KReplay.lz_vm "##XSI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C!ty;8list_ind!uC<6option00I!tz=Z00C56Stdlib6ZArith6BinInt1Z2le!u\>Z01!s`<3add!sC<6of_nat!uO<6length!t'=pow!tf@2!v025Logic2eq00C4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_memC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4ClsW3Lib3Mem2wa!z[=bool00!vW<4andb!vU=lebC!{>@;bv_unsigne!x+=3ltbC4!sC&5Lists4List9nth_error!xg=to!xg$!t%<subK!}PA!z1=9leb_spec0!v^<7reflect!}s/!sI23na!t3At!t3&!|C>tK!x/A1C!z]79False_ind!v|+9micromega;ZifyClass!u<$w_iff!sMB5mkrel!t988iff_reflK!|6;1!t'B6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!wy@!wV44Znat5Nat2Z9is_nonnegI!t75:ZM!tB,!s`$!~0$00K!sR56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eK!#92>4uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!#;{H1!tAD3Op205!t=E3!sIE1K!vbA!sF=!#=6&2!t}I3!w3F3!x^<8B!sJ&!sH6!{k-CZ!sT$Checker_sou!#4?7!sX-=!sX0C!{C<4f!z-5!#3x$5False!#:w3!sC%3no!#6OB2!#9'A2!#5\8eq_ind_r!#>R:5Riscv7Prelude6bv_eqb!x;D1!#<R@D!#<R,_in_range!v483and00!stA:bv_modulus!#?|~m;wa!#>XD4of_N!#7rA9and_morph!#9XBeq_iff!#F8=N!#=]B2!#8b=8inj_succK!{B@!#8a/!}]E5Psatz06!sOK2!tLN!#5rE7!#3#E5!#B\<eq!#Dk<8eq!#A/$!#4YH!#Ax<8sub_diag!y?Cnot!y?&!sq;>pow_po!#=s+!|S64True!#LQ=:pow!sf9!yc,:comparison!sp>7!sL%e!wJF7!y6K4!xb>3Pol!#9R-!#Lv53!w&B;!#Dx%_rev!y,=max!#6>77iff_sym!|t>7inj!#F%9!#D3'@!#Ot$_!#J:$_eq!yQ=max!zB$!#OE8or!#AsG6!|VE4!uf86!#8~$!#77@6bv_addK!#V>C1K!zm=1!#7r~m7wa_succ".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition wa (a : Z) : word := Z_to_bv 64 a.

Lemma wa_unsigned : forall a, (0 <= a < 2^64)%Z -> bv_unsigned (wa a) = a.
Proof. intros. unfold wa. apply unsigned_lit. assumption. Qed.

Lemma wa_succ : forall a, (wa a + 1 : word) = wa (a + 1).
Proof.
  intros. unfold wa. apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  change (bv_unsigned (1 : word)) with 1%Z. unfold bv_wrap. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma wa_eqb : forall a b, (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  bv_eqb (wa a) (wa b) = Z.eqb a b.
Proof. intros. unfold bv_eqb. rewrite !wa_unsigned by assumption. reflexivity. Qed.

Lemma wa_add_nat : forall (a : word) i, a + Z_to_bv 64 (Z.of_nat i) = wa (bv_unsigned a + Z.of_nat i).
Proof.
  intros. unfold wa. apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned. unfold bv_wrap.
  rewrite Zplus_mod_idemp_r. reflexivity.
Qed.

Lemma firstn_skipn_step : forall {A} (bs : list A) k n b,
  nth_error bs k = Some b -> b :: firstn n (skipn (S k) bs) = firstn (S n) (skipn k bs).
Proof.
  intros A bs. induction bs as [|x bs IH]; intros k n b E.
  - destruct k; discriminate.
  - destruct k as [|k]; cbn in E.
    + inversion E; subst. reflexivity.
    + cbn [skipn]. apply IH. exact E.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section WithSegs.
Variable segs : list Segment.

Definition mrd (m : word -> option byte) (a : word) : option byte :=
  match m a with Some b => Some b | None => seg_rom segs a end.

Lemma rdn_unfold : forall m a n,
  rdn segs m a n = match n with
                   | O => Some []
                   | S n' => match mrd m a with
                             | Some b => match rdn segs m (a + 1) n' with Some r => Some (b :: r) | None => None end
                             | None => None end
                   end.
Proof. intros m a [|n']; reflexivity. Qed.

(* [comment removed for export] *)
Definition bytes_at (m : word -> option byte) (a : Z) (bs : list byte) : Prop :=
  (0 <= a)%Z /\ (a + Z.of_nat (length bs) <= 2^64)%Z /\
  forall i, (i < length bs)%nat -> mrd m (wa (a + Z.of_nat i)) = nth_error bs i.

(* [comment removed for export] *)
Definition wr_at (m : word -> option byte) (a : Z) (n : Z) : Prop :=
  (0 <= a)%Z /\ (a + n <= 2^64)%Z /\
  forall i, (0 <= i < n)%Z -> wview segs m (wa (a + i)) <> None.

(* [comment removed for export] *)
Definition ro_addr (a : word) : bool :=
  match find_segment segs (bv_unsigned a) 1 with
  | Some seg => negb (seg_writable seg)
  | None => false
  end.

(* [comment removed for export] *)
Definition mem_inv (m : word -> option byte) : Prop :=
  forall a b, m a = Some b -> ro_addr a = false.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma bytes_at_rdn : forall m a bs k n,
  bytes_at m a bs ->
  (k + n <= length bs)%nat ->
  rdn segs m (wa (a + Z.of_nat k)) n = Some (firstn n (skipn k bs)).
Proof.
  intros m a bs k n (Ha & Hlen & H). revert k.
  induction n as [|n IH]; intros k Hk.
  - reflexivity.
  - rewrite rdn_unfold. rewrite (H k) by lia.
    destruct (nth_error bs k) as [b|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    rewrite wa_succ. replace (a + Z.of_nat k + 1)%Z with (a + Z.of_nat (S k))%Z by lia.
    rewrite (IH (S k)) by lia.
    f_equal. apply firstn_skipn_step. exact E.
Qed.

Lemma bytes_at_ov_read : forall m a bs k n,
  bytes_at m a bs ->
  (k + n <= length bs)%nat ->
  ov_read_bytes segs m (wa (a + Z.of_nat k)) n = Some (firstn n (skipn k bs)).
Proof. intros. rewrite ov_rdn. apply bytes_at_rdn; assumption. Qed.

(* [comment removed for export] *)
Lemma bytes_at_read : forall m a bs (k : Z) n,
  bytes_at m a bs ->
  (0 <= k)%Z -> (Z.to_nat k + n <= length bs)%nat ->
  ov_read_bytes segs m (wa (a + k)) n = Some (firstn n (skipn (Z.to_nat k) bs)).
Proof.
  intros m a bs k n H Hk Hn. rewrite <- (Z2Nat.id k) at 1 by lia.
  apply bytes_at_ov_read; assumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wr_at_store_ok : forall m a n (k : Z) (j : nat),
  wr_at m a n -> (0 <= k)%Z -> (k + Z.of_nat j <= n)%Z ->
  store_ok segs m (wa (a + k)) j = true.
Proof.
  intros m a n k j (Ha & Hn & H) Hk Hj. revert k Hk Hj.
  induction j as [|j IH]; intros k Hk Hj; [reflexivity|].
  cbn [store_ok]. destruct (wview segs m (wa (a + k))) eqn:E.
  2:{ exfalso. apply (H k); [lia|exact E]. }
  rewrite wa_succ. replace (a + k + 1)%Z with (a + (k + 1))%Z by lia.
  apply (IH (k + 1)%Z); lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma write_to_mem_spec : forall bs m (a : Z) (x : word),
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  write_to_mem m (wa a) bs x =
    if (Z.leb a (bv_unsigned x) && Z.ltb (bv_unsigned x) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (bv_unsigned x - a))
    else m x.
Proof.
  ltac2:(KReplay.run1z (kr_t_Mem ()) [] "#&$Rp%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1S18g002[Q17Q18Q11Q12Q!s`'Q!sO%O1S19O1S1:O1S1;g003=Q!sc%<pB1!tR$=g003_S1>Q!sG$4=S1?g004YS1@f1O2S1AQ!s8$57S1Bf2g005TS1Cg0064S1DQ17f4O2O1O2g006TS1Eg0071S1F!tW$!u4&GQ1FQ!t[%HO2S1I!sU$7OS1JQ1<g007iS1Kf4g008mS1Lf3O1f5f2O4g00:MS1M!sM%:mS1Ng00;KS1Of3g00;hS1PQ1:f2O2S1QO2S1Rg00<RS1SQ1QQ1Bf3Q1CQ!ty%5!ty%O2!tN$<oS1T!s=$g00=MS1Ug00=mS1VQ1Qf3O2O1S1WO3f4f2O1n010!s#$20000O3!va%!s+%i201xpB1120i211a!s1$1i221m!s1$2S1Xi232bspB0123Q1=Q!w:$Q!v~$Q1Bf2!tt+g00>JS1Y!wr&ZO2S1[O1S1\O2Q!vY&>jS1]f3Q1Q!s5$?MS1^Q1?!s8&Q1RO2Q1Of4Q!v;%3O2S1_O2S1`Q1MQ!sR%5!sC&4O2S1aO2Q!wS$f8f6O1!sL$<Q1Nf1Q1S!sO&6O2S1bQ1Bf7Q!xq$@0S1cO!y=$dO2S1eO2Q!vp$Q1ZQ1UQ1VQ1bf7!w;$3!t#%!vd3f1Q1?f6!t0&5O2S1fO2S1gg00@OS1hQ1bQ!t+%iQ1^g00A2S1j!s<'Q1eO2S1k!ts,7O2S1lQ1Bf8!vp$!tn$O2S1m!up'j!sP&8O2S1nQ1Bf9!sP1o!v$&<f:!v$-g00ANS1p!{}%q!u_4!sz$:O2S1rf;!ui%S1s!sk%!ul7!tU'9O2S1tQ1Bf:!tU1ug00AnS1v!t]1sO3g00BMS1w!sk$rQ1Bf;!sa,S1xO2!s@0@!sv%yg00C4S1z!z9$>!sI$>f0!zP$0!s4%Q1>g00CYS1{Q1jf1f0O2O1i241y!sM$4!sS%S1|!t+$rg00D7S1}!sa$rO2Q1x!tB&!t#-@O1S1~!zf$DQS20!tM'!s%/B!sX0!s19B!sS'}!tu%E7S21!u'+EZS22Q1B!u'&4O2!s^$2i251n!s1$5S23f;f;!sg%f;O2!vS'Q1~g00F>S24g00FcS25!tj-C!s%$!tb825!ss%Q1Cf0O1!tB&0S26Q1cQ1@!sD'@O2O<OBO<f0O4Q!wP$GBS27Q1[O1!~_$@Q1\O2p-!v<+Yg00GgS28O1Q10Q28O1g00HSS29!ug%I1S2:Q1>O1f1g00IOS2!w>$2O2S2<O4S2=g00ImS2>!sL$g00JKS2?g00JoS2@!s;'KZS2Ag00L9S2BQ2Bg00LYS2Cg00M9S2DQ!sQ&Q2AQ!sG$Q!sB%]S2E!tX%NHS2F!s1&kS2G!#8E$2S2Hg00OPS2Ig00P7S2JQ1>Q!sQ$Q14O2S2Kg00PZS2L!vD'S2MO3O4g00Q=S2NO7g00Q]S2OQ2BO1Q2?!t\7Q!ts9Q!tn$Q!t3$R?S2PQ2HO4Q2NO7S2QQ!sz&g00RfS2R!sh7f4O6S2SO8O8g00SJ!sJ,CO2S2Tg00Slf0f2!xV$MQ1p!#6D%Mg00T^f0f2O2Q1pO3dg00U!uu$1@f1O3O4S2Ui264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!yz$9i2:4__x!z0%:i2;4__p!sB%;!y]-jf1Q1Bf0!~d&Q1?f1f2O2f4!#:^-pB1129!s+$:!s+$;f0g00UiS2!#50&=O2S2Wf>f2f7O5i2<7__arith!tk$<i2=4cstr!s4$=i2>2l1!s2$>!#9O'!#6M0Q1p!vN$S2XQ!#5}:ei2?2l!|{%?f0!ws$VFS2YQ1uO1S2Z!w>$!t$&O2S2[!t9;g00V_S2\O2S2]!t>=!#3-$f0O1i2@1bi2A1ri2B1ln10212@12A01021112B11125!uY$@!s+$A!sc$Bf0O1Q2YQ1gO1Q1iQ1kQ!#9q+!#9P8Q2\f!u5$^Q!#9#>uQ!uV;2\!vi&_!uQB!tl&Z!sp?!vC%`!w[?C2n!w[%Cf0O1!v:L5!sTK!tj%Q1Kf4Q!#D;$Q1Zf2O4!xA-RQ!#Cg-\!#C[$!#=',!#C>;ei2D2Hl!t`$Di2E2Ha!s2$E!#7b$!s+$!|V%2!#H+&X!#C6BW?S2aQ17f6f5O3!#E;$!#C1&W_S2b!sa$L!t{&F!#5w'cO1S2d!sC$!uh&!s2$!#Fl%X=S2eQ1:f0Q1Lf5O1O3g00XjS2fQ17f9O2S2gf6!vt$!u[0!u:%f0f7f3!vS0`!vS$_Q1Bf4!u6+Q!u1%8f7O3S2h!#GI+!vl&2h!#@q&_!#Ib%3f5f3!tC3S2iO3!tH$@Q2b!t@$!tF+OQ2c!#Ep%!w{&!s7$!#He&6O2S2jO1S2k!tH/f6!tG'QQ2c!tH%!s{&!v6%2!y4&O3Q!v1%7O2!xc7!s41!tc$!{c$0Q2iO3i2F1o!u/$Fg00YL!#Jl%g00Z?S2l!#=5&Q!#B4%Qg00ZZQ1:!vE%g00[Cf4Q1wQ!sR,_O2S2m!sU$_Q1EQ1Gg00\lS2n!s^$S2oO2S2!}i$qO2Q2lQ!sT,IO2O2S2rg00]JS2sQ2mQ2qQ!su1!#?v/HO1S2tO2S2u!t^$^3S2v!s]$mQ1}p-0Q2mO2Q1J!s1%Q2mO3eO3Q!#D8=|!t8$_!#@N&_O2Q2pQ2uQ!#CE8E!#CEEE!sS'!sy$!#C@&Q22Q1E!#C;2!#35$!u^$G!tR'GO2Q2oQ2tQ24g00^YS2w!tQ,2nQ2n!#C+:w!tC'n!#C+-Q1:Q1H!t,'H!#C%$S2xO<O6f0O4Q2rQ1w!~M&5!#L`$_7S2y!zt&8O2S2zO1S2{O1S2|O2S2}!x-$!sZ,BQ1CQ!sK%~!~W,!~{&S30!wJ-?!u40?!s='{!#=I$0O2O!#4D$!#HR&31Q2}!t5&!um/!#>,%!#3k'3!#Ek&33Q2~O1S34O1S35O2Q!#HZ^23f5f!#F}%f!ss$|Q35Q24Q!#GcK6Q2{Q34!sZ&!s]+2y!s]&33g00_VS36Q2zQ2~!x4'~!wq$<OBQ1I!s%$!x0%I!#?P%>!s=%O3eS37O<f2O4Q30Q27!w~&9O2S38!#HF+CQ38O1S39O2!tP'aQ28g00`:S3:g00`fS3;!#F_$aOS3<!tt&!s%%1cO1O1S3=O1S3>O2S3?Q!sT$Q!sO%3=O2S3@!s4&1cO2S3AO3S3BO3g00b8S3CO2Q1YQ28!#58$!#Id$Q2=Q!#I1%!#FvXMQ!#Fq-Q!#Gj_!#I0$K!s/'HQ!#I%%!y|,DO3S3EO3Q2Pg00bd!sN$!sK%GO2Q1:O3S3F!t[h!uO%K!#IB&3G!#IB,cGS3H!sc83G!#JFBQ2IQ!tq+O7O8O8O8Q2TQ2U!#Hq$!#He$!#H\$!{'$9!s+$:!yM&!#>Z'1!#>_%!v<,I!~Q&!z2%f2O2S3J!#9#'f3O2Q1jf3!#8L%!#Hi1!#Ho1f0!#<$+;O2O1f8f1f2f6O!#A{$<!#HR&G3Hl0!s3$Gi2H3Hx!s3%H!|6,PQ1:Q1Lf!tt$f4O3Q2b!~-$!sD$J!#=[21Bf6!uL/KQ1f!#=j%fQ1BQ3KQ39!#=X/9!#=X&fQ3K!#=X-g00ckS3LQ1ff0O2!#=V%:O2f7f5!#=VB!ta,f6!tQ1f6!#@e2:f9O3S3M!#@e33M!tj+f6!#@e%!tJ6O3i2I1z!xW$Ig00dHQ1af5O2Q1^!ve'af5O3Q3L!s@&S3NO2!s5$!t$$!#Is&!sR%bf7O3!vz99!vz/OQ1nO2S3P!uR$n!v}$O!xg,<O2S3Q!uI1f<!uH'nQ3O!w4/f1!w#&=O2f:f8!w#N9!tV$!tS+!#^j$2yQ!tK$!#DW1!w7$=f<O3!tW+f9!vy&!tD6!#LE$!v5%lf8O3S3RQ1]Q!ur+S!#c0$!s7'Q3PO2S3T!vM&:!vM,Q1tO2S3U!w1'!}<$;!sF/rO2S3V!w>2!#cc-!vo$WQ1BQ1Bf=!wP/X!w<,@O2S3Y!s=%ZO2S3[O2S3\!wE&@!ul&3WQ3X!#a8%3]!w@&AO2!w+>=Q3W!w+%!tR$f=!w+'Y!w+:Af@!w++3Wf=!w+&>f<!#Hf33^!#e=%Q1Bf<!v3/!uo$;O2O2S3_Q1h!u0$!uN$`!#dX%!s7&Q!u_%aQ1SQ2!vC'!#8M,!v@,A!|v'S3b!wT'!#cp&>O2!sa&?!sa7B!sa,c!wo1!#eC%fD!#eB/!wS$dQ1BfA!#B9-!w=%e!w=&EO2S3f!w@>AQ3dO2S3g!wC$!su'!wC$!te%D!sy$!wJ7EfD!wJ,d!uq&3fBf@!wJ5h!#fs0?!v%+@!v%7C!v%,iQ1]!ts+j!#l%%!s6%Q3gO2S3kQ1OfB!t#&A!s\%l!{p+fC!s@&B!s@%m!vy02X!vy&H!vy0DO2S3!~M$E!vy5o!vy&IO2S3p!vy:!|i%!sj+!vn-H!vn'S3qO2S3r!vt2IfH!vt,nfE!vt&FfD!vt5s!#mW&D!u/&C!u[%t!{3$nQ!t0%u!{3'!s7%Q3!~k$v!~Z,E!wT$fF!tv0I!xf,S3w!{23F!sY%G!sY0J!sY/x!w/9L!w/0HO2S3yQ1BfI!w//S3zO1S3{O3S3|!w5&MO2S3}!ux3~!|22!vc&MfLO3S40!vf'y!wt$41O1S42O3S43fJfH!vo444!ze1G!u\%H!u\0K!u\-45Q!#n^&Q3|Q43O3Q!#nV$!uL+!s`-LO2S46O1S47O1S48O2S49O2S4:!sX0BQ1CQ!sN%;!z=02S4<!#Ql@3y!sm$}Q1>Q3yO2S4=Q49!s~&!sS,33Q4;O1S4>O1S4?O2S4@!#L|bIf!#KP%fIO2Q48Q4?!#L|Q47Q4>!#L|=Q36Q46Q4!#o$%Q4;!#Lw&O<S4Af0O4S4BQ4<!#W30!x8$!xm$CO2S4DQ1jQ4CQ2pO2S4E!#V}$!s<+!#V}%4FQ2sQ4DQ4E!sB,2uO2Q2v!s=$D!#VX%4DO!#VX&!s=$!#VXE4C!t7$!u9%C!#VX+!#T#$FO4S4GQ4F!#T&+K!y[0NO2S4HO1S4IO1S4JO2S4K!#S}-K!yX'!sK$L!yX/!#S}$4M!#S}=31Q4K!sm&!yG1LO1S4NO1S4O!#SBdKfK!yD&KO2Q4JQ4O!yDSIQ4N!yDCHQ4L!w1'L!#S=137O<fHO4S4PQ4M!#R~+OO2S4QO1S4R!#S%+4QO1O2S4S!#tQ-Q!#tL-!#Qfc!#Pr&3DO3S4T!#Qt/S4U!#PB`Hg00djS4V!#PG,4W!sz,SO8S4X!#OUH!s+$;S4Y!v&-?Q32f1O!#Mp%f2f1O3!#pr&S4Z!#pu:S4[f0Q!#ps'MO2S4\fNfAfE!#O40!#O,$!#N~$S4]i2J2l3!s5$J!tC&<Q!#8['2XQ!#8/:^O3ei2K2l!#[\$K!#nm&45O1S4_!#7t-!sg%O3S4`!#3W/!#6V$a!#7Y%!#3M$b!#3M%!s<'!#3M&cQ2sQ4aQ4b!sB,!#3M'a!s:$!#3M$a!#3M+aQ4a!#3ME!#89$4=!#3E0EO4Q4c!#3B+J!#3B/!v~$dO1S4eO1S4fO2S4g!#3B-J!#3B&!sK$h!#3B5i!#3BAg!sm&!#3B0hO1S4jO1S4k!#3BdJfJ!#3B%JO2Q4fQ4k!#3BReQ4j!#3BBdQ4h!#3B&h!#3B6GO4Q4iQ27Q4H!#_5'4LO2Q4YQ!{?1LO2S4lfMf@fD!{??mO2S4n!{64]!{6<o!#w\/!#sc:i2L2b!#XL$L!s+$!#t?$>!{d'3tO1S4pQ3uQ3vQ!#Ct'!#CJ'!tX,^!tX<qO3f1Q!#AG$4`Q!#<w$4]!t=$KS4r!}]6_!ss<s!uM'!tq%4_Q!v46`!se<t!se'!#wGD!v-/5!sTP?!v\+iO1S4uQ3jQ3kQ!#KB'!#K12]Q3oQ!#JO3!#I:%3t!wC<!se,|Q!#G#34vQ!#F3%!#Ea/}Q43O3S4wQ!w?-4vQ4^!vw4!s[-!#5H+xQ!zI%y!sa-o!vsY!vE%!ys>4vQ!yS1x!yS1>!u70!y0+?!y0+!ts/tO3ei2M2n!#mC$M!tyP!yD~!$%O+3_O1S4zQ3`Q3aQ!#U|'!#UJ12^Q3eQ!#Th3!#SN%3i!z'C_!z'a_!z'9{!z'-!#dX$IQ1!#dX&!#Ne$NO2S4|!#NK/NfMO3S4}!#NK$f0!#P6%3!#{u%I!sq%Q1@!sr,!sh+!s\$f0!sU01}!tx$!sF%!#OI$@!sG$2Q1VfIf!$#^$eQfIO1O6Q3yf@O6!t#'{!{j:4xQ1wQ2YQ4:!#>P%<O1S4~g00f3Q!#N`'4@O2Q4AO3f0O4S50Q4~Q!#H}$!#Dt$4RQ4Sg00f\Q1GQ1HO2S5!#P_$@Q1GO2S5!#iz%!sB$!s?'I!#ij&S5!$G>%S54!sN'!s\$5g00gDS56g00g`!t&%f1!v1$!$%#&ES57Q55Q56!s`'I!#ji,!sF$8f1Q1}g00hDg00h!td+O2Q52eO1S59Q53!#C],!#Fd59Q1>!s+';Q1>f3O2f3Q!$<:%O4f1Q2<O4S5:!#G5Ag00iKS5;!#FLVQ2I!#qK3!$;^$5O2S5<Q3DO3O3!#Fh&5=O6S5>!#Gia!tC,4TQ5<!t,-?!t$,!$;O85O6S5@!#p^Ji2N4__x!{V%N!s+$;!w[1!$:5'3!#E?$5AQ2V!yP'BQ1jf!#_F&1!#fI,5Cf3!sU%Df5!$:^?N!$:d&Q2VQ!#_}'TO2O1S5E!#@c%PO2S5FfQf7f@O6S5!#@T$<S5Hi2O6__sat2!s9$Oi2P!s6%!$:r$P!s<%!s+$!#A7/!s+$M!#8>+{!#9l}{!#9l:!~+3Q51Q54Q57Q58Q!|/22aQ28Q3:!#{8/!#{[&2S5Ig00ioS5J!#|+$jX!s-%k9!wY+KQ3AO3O3Q!#{L[!|P;QO6S5L!zX+!#ODP!#OA-f0f!ty$M!yz-NQ!#O;<!yL%!y0$<fH!#Fm&S5O!xe-!xqA>!xq0!#>14!wv%!#6|9!wv5Q5Hi2Q!z@%!#PC$Q!tM-Q!tS5i2R2n!zz%R!tY0!#E/'!#??~!#>i$!#E#D`!#=z``!#=z75P!#E#04w!{~W!#9/5!#8^CQ5=!#7GB!{Q:5?O6S5!$KY'Q!#6hL!#6`;5AQ5D!{V-R!#6/HQ!#5[+S!yy-!{TK5P!#@+,!{T[!u>0!#4O2@!s/&5I!#3~A!wuE!$,{E5<!#;i'T!xJD!#=5C!#]F,!xP%!xRb3J!#;o&f1!$AW$2!x`-U!wZ$>f3f2O3S5Vf6!xo2!#;~C5E!#5[$4f7fHO!th%!#UL$!#4,A!s+$R!y+0o!#4#XB!#;MB5P!#;M\Q!{J&!uDG?!uD0s!$Mg0!#7xVOi2S!#7x$4!t/$!tY/S!tS5i2T2n!#8J$T!tY0!#7x'R!vwP!#Pg~!#PgKi2U1!$N5$Uf!#Pl&RO1Q3SQ3TQ!$+='!$'~13\Q3]!$%`6Q!$%`%3_!#QSA1qQ3e!#}~6!#QVLXQ3o!#zr6!#:]LX!#ey'!#:`2W!#:`+g00kWQ1JQ25Q2yQ3{O1S5XQ4!~1$Y!~@%Q1Bg00lBS5ZQ1@Q3zO2S5[!#G]-\Q!sA%4!s4$]!#ep$!#an%JQ25O1Q1C!ss%O1!#b2$g00l_!t-'Cf1!sI$f0!#6a$JQ25f1f0O3g00m<!$Eu%!#Ie$!$Eu%Q5XQ5\!#c%A3{Q5[Q24!sA$!#d+'U!#c~/CQ1>!u5%f0!$e6'5^g00m_S5_Q3zQ3z!#y$&z!#cm$Q42Q5]!t#D5^Q5_Q41Q41!#dV&1!sg'!#3J8g00nLS5`Q1@Q1VQ4lfMO2S5aO2g00nnS5bQ2l!#Rs%5!$pa&!u5&!s7$S5cQ5aO3!#k5$1?Q5aQ1@!sO,cQ1@O3!#R/$Z!t4'\fN!#i7$>Q!tI+!#L0$NO2Q1BfO!$#b/5dO2Q!tX0d!tX3dO2S5eQ5d!tX/d!tX0e!tX6!tC%O!tC%P!#}q0Q1>p-0!#Ax0!#J~<2yQ3>O1S5fO1O2!#=j&!tH%K!sM&5fO2S5gO3Q3BO3S5h!#>'&!s{25g!#>R,!so2@O3Q3AO3S5i!#>k+!sf55i!sB45h!#?@1!s$%!#VF2<f1!#VK/4!#VK0O4!#VCDoHS5j!#>o7!$FH9!#TR96O6!$F`C4Vg00olS5kQ!#Vq'2G!$}A+O2S5lQ3EO3S5m!$G0'!tW<!t<?5mQ2PQ2M!$Ii'!tiD!sS,!tC$!#BNB!vRQ!#CsBIQ!v2%5lQ2HO3S5n!u/I!#ZT$3!#6j'oQ4VQ!sc+!vZ[n!vZ2!x`97O6!vHG!t9@3EQ2PQ5l!$NX3!s[?4T!u\$o!u\'!#FJQi2V4__x!#8y$V!s+$;i2W4__p!#80$W!#3Q55bQ2lf4!#4N$f0Q1Vf3Q3IO2S5p!#4u-p!#4u,!$o^$!#4t%!#5h,1Vf4f3O2S5q!sQ+2Q5q!sn/q!sn$f6!#53$?Q!$db$!#5I&!$Ix$!#`G$cf4!%+=0!#H'?V!#H1$!s+$Wf0!tL&3!tw$!tm+!#6i%QO2S5rQ1BfR!#6l15rfRf3f1f2f4fEO9!w1$<i2X2z!#D~$Xi2Y2H!s2%Yi2Z2z!#Dl$Zi2[2H!s2%[!s+$!#Fk4JO4Q5Yg010O!#?_%!$9=$4C!#{c%!$>Q/1S5sQ25!#@l&TQ17fN!$;+/J!#9$$K!$?22!#k+/OfNO3f0!#jF'5!#jF0}Q5s!#jA$!tY&!#kL$f0O6i2\1!u/%\!tS&5W!#Q>,K!#Hr-`!#Q>Y!#UdU!#OvC!#eM-!#P@9U!#VPY4WO6S5t!#P~/S5uO8S5v!#VZdBQ5DQ1?Q3I!|S%w!{'&4f3O3!#Q9'f7!#QA&x!s/'y!#Q3T7f@fDfHO8S5z!{K%!s+$!#NrFC!#M?+WQ!$#PI!s_$!$#J4!#Q8>WQ!#~z9!yyP!$6KS!#dI,!yT]!y8,2SO8S5{!y3P!y,-5NQ1?Q5Cf2O2S5|Q5V!xv,!#\h%S5}!xm@!#eN0DfHO6S5~!xb%S60!xeGS6!#kg$K!xh0s!#v-7!~hNQ!tL&!#^KAS6!#eI$M!tL0!$'R~!$'R1!$'JH!#Qm`]!#Qm:63!$'P5!sP%!$'S$64!#e`~!#e`R!#eD,v!#eDgRQ!#55HQ!#4vS!{4,63!#~<7}!w0+O2S65!sS-!#t+z63!#5K0!x[-!$0S'66!x^&!{}&>!u=0!#o{766!}K&!}~&R!sY0!#n{~!#n{'!$/<V!$/4H!#\_`_!}pd_!}p<7!}p1!}_Z!$J,TQ!#@lZUO6S68!}x,!#:U\MQ5|!#:H'Q!#:@BQ!#:-+!#H@$!#:-C:!s/$!}x-7!$169!{a+!#:-G9!tF-!#:-=;!s/$M!tL0!~q|7!~q-!#43+7!~IC!#HX~!#HXl!z+/uO8S6<!#Gmi5w!z=-!#GO&6=!#9@xR!xx0!#~K~!#~KW!#56``!#56;>!#569!|-&!#:7,>!#z^9!#:7+:!vg3>!#u3|6>!#<T0!#<@'!#Ax~!#AxU!{sgAQ5RQ!{^{?!wu0!#wd7!#4>[!#h\:3?!$$0c!$#[f!#P5,!wm%!$#[d5UQ1?f2f3!$#V,Q1?!#^G$!s9/JQ1>f5!%,-$!#Os&8!xP2!s+5!$#xI!#P1$9!xx-!#|1A!s+$T!xx0!#|'~!#|'~!sT+Uf0O1i2]1e!sY5]!sY4!#6-/!%,M'5!#xy,6?Q!%fI$SQ1aQ1BQ6?!%;v$2O2S6@!#`l%8!#`l&aQ6?!$xe%6A!s~&3NQ2gf6f4!#7-2!#7~1!tT-f5!tD1f5!$BR'!#aS%9f8O3S6!$~a'O!$y&&6B!tZ+!%kd%3!tJ7S6CO3e!#bm$!%L{&2f0!$M,'!t[%6@Q!u=+!%J@$4!%MP'!uKI!t5$i2^3Ewa!w:$^i2_2Hx!s2$_!%N^-Q!%NY,4O!%KI+8O2f!xr%!t$0!x\$1S6DQ2df6f2O4f5Q6DQ2cf2!$ct+3!$ct%2jO1S6EO1S6FO2S6G!$cj-3Q1BQ2k!$cb46H!$cb@6G!se&!$cb/2kO1S6IO1S6J!$cbd3f3!$cb%3O2Q6FQ6J!$cbQ6EQ6I!$#_A2j!uw$!%D=$k!$cb60O4S6KQ6H!$o~+7O2S6LO1S6M!$Po&CQ6L!|F%N!t7$!#Lq2;Q1>f1O2!#87B!%?i+!$9LF4T!#q-'!#7q@!x7'@f0!xl&@Q5C!$Rs/9f0!{=$!#TQ$!$ej/Q!uv%6MQ!uT&!$Rk;<f1!#{9+!$rch!s/%5o!$R#%Q2PQ!%D+5!sqE4TQ5o!sf2!%BsP!|B$0!vV$!|T-!#cq%!$Vb2!%BA+39!}]$3!vv5O5O6g010k!#4:%3O1g01!#4I%!}J%g0123O3O3g012Of3O1!#4X+!%]k,!#5r$7f6O3S6O!%]w?!#6M&6O!#6A4O!%^+>!v'$D!s+$!%]x5i2`2IH!s2$`!s+$!%Z`%f0O5!s6%o").
Qed.

(* [comment removed for export] *)
Lemma bytes_at_write_same : forall m a bs,
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  bytes_at (write_to_mem m (wa a) bs) a bs.
Proof.
  intros m a bs Ha Hl. split; [lia|]. split; [lia|].
  intros i Hi. unfold mrd. rewrite write_to_mem_spec by lia.
  rewrite wa_unsigned by lia.
  destruct (Z.leb_spec0 a (a + Z.of_nat i)); destruct (Z.ltb_spec0 (a + Z.of_nat i) (a + Z.of_nat (length bs))); cbn [andb]; try (exfalso; lia).
  replace (Z.to_nat (a + Z.of_nat i - a)) with i by lia.
  destruct (nth_error bs i) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
Qed.

(* [comment removed for export] *)
Lemma bytes_at_write_other : forall m a bs c cs,
  bytes_at m c cs ->
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  (c + Z.of_nat (length cs) <= a \/ a + Z.of_nat (length bs) <= c)%Z ->
  bytes_at (write_to_mem m (wa a) bs) c cs.
Proof.
  intros m a bs c cs (Hc & Hcl & H) Ha Hal Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold mrd. rewrite write_to_mem_spec by lia. rewrite wa_unsigned by lia.
  destruct (Z.leb_spec0 a (c + Z.of_nat i)); destruct (Z.ltb_spec0 (c + Z.of_nat i) (a + Z.of_nat (length bs))); cbn [andb]; try (exfalso; lia);
  apply H; exact Hi.
Qed.

(* [comment removed for export] *)
Definition upd_bytes (cs : list byte) (k : nat) (bs : list byte) : list byte :=
  firstn k cs ++ bs ++ skipn (k + length bs) cs.

Lemma upd_bytes_length : forall cs k bs, (k + length bs <= length cs)%nat ->
  length (upd_bytes cs k bs) = length cs.
Proof.
  intros. unfold upd_bytes. rewrite !app_length, firstn_length, skipn_length. lia.
Qed.

Lemma upd_bytes_nth : forall cs k bs i, (k + length bs <= length cs)%nat -> (i < length cs)%nat ->
  nth_error (upd_bytes cs k bs) i =
    if (Nat.leb k i && Nat.ltb i (k + length bs))%bool then nth_error bs (i - k) else nth_error cs i.
Proof.
  intros cs k bs i Hk Hi. unfold upd_bytes.
  destruct (Nat.leb_spec0 k i); destruct (Nat.ltb_spec0 i (k + length bs)); cbn [andb].
  - rewrite nth_error_app2 by (rewrite firstn_length; lia).
    rewrite firstn_length. replace (Nat.min k (length cs)) with k by lia.
    rewrite nth_error_app1 by lia. reflexivity.
  - rewrite nth_error_app2 by (rewrite firstn_length; lia).
    rewrite firstn_length. replace (Nat.min k (length cs)) with k by lia.
    rewrite nth_error_app2 by lia.
    rewrite nth_error_skipn. f_equal. lia.
  - rewrite nth_error_app1 by (rewrite firstn_length; lia).
    rewrite nth_error_firstn. destruct (Nat.ltb_spec0 i k); [reflexivity| exfalso; lia].
  - rewrite nth_error_app1 by (rewrite firstn_length; lia).
    rewrite nth_error_firstn. destruct (Nat.ltb_spec0 i k); [reflexivity| exfalso; lia].
Qed.

Lemma nth_error_write : forall m a bs c cs i,
  bytes_at m c cs ->
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  (i < length cs)%nat ->
  mrd (write_to_mem m (wa a) bs) (wa (c + Z.of_nat i)) =
    if (Z.leb a (c + Z.of_nat i) && Z.ltb (c + Z.of_nat i) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (c + Z.of_nat i - a))
    else nth_error cs i.
Proof.
  intros m a bs c cs i (Hc & Hcl & H) Ha Hal Hi. unfold mrd. rewrite write_to_mem_spec by lia.
  rewrite wa_unsigned by lia.
  destruct (Z.leb_spec0 a (c + Z.of_nat i)); destruct (Z.ltb_spec0 (c + Z.of_nat i) (a + Z.of_nat (length bs))); cbn [andb];
  try (apply H; exact Hi).
  destruct (nth_error bs _) eqn:E2; [reflexivity|]. apply nth_error_None in E2. lia.
Qed.

Lemma bytes_at_write_inside : forall m c cs (k : Z) bs,
  bytes_at m c cs ->
  (0 <= k)%Z -> (Z.to_nat k + length bs <= length cs)%nat ->
  bytes_at (write_to_mem m (wa (c + k)) bs) c (upd_bytes cs (Z.to_nat k) bs).
Proof.
  intros m c cs k bs Hat Hk Hkl. pose proof Hat as (Hc & Hcl & H).
  split; [lia|]. split. { rewrite upd_bytes_length by lia. lia. }
  intros i Hi. rewrite upd_bytes_length in Hi by lia.
  rewrite (nth_error_write m (c + k) bs c cs i Hat) by lia.
  rewrite upd_bytes_nth by lia.
  destruct (Z.leb_spec0 (c + k) (c + Z.of_nat i)); destruct (Z.ltb_spec0 (c + Z.of_nat i) (c + k + Z.of_nat (length bs)));
  destruct (Nat.leb_spec0 (Z.to_nat k) i); destruct (Nat.ltb_spec0 i (Z.to_nat k + length bs)); cbn [andb]; try (exfalso; lia); try reflexivity.
  f_equal. lia.
Qed.

(* [comment removed for export] *)
Lemma wview_write_mono : forall m a bs x,
  wview segs m x <> None -> wview segs (write_to_mem m a bs) x <> None.
Proof.
  intros m a bs. revert m a. induction bs as [|b bs IH]; intros m a x H; cbn; [exact H|].
  apply IH. unfold wview in *. destruct (bv_eqb x a); [discriminate|]. exact H.
Qed.

Lemma wr_at_write : forall m a n c bs,
  wr_at m a n -> wr_at (write_to_mem m c bs) a n.
Proof.
  intros m a n c bs (Ha & Hn & H). split; [lia|]. split; [lia|].
  intros i Hi. apply wview_write_mono. apply H. lia.
Qed.

Lemma write_to_mem_some : forall bs m (a : word) x b,
  write_to_mem m a bs x = Some b ->
  m x = Some b \/ (exists i, (i < length bs)%nat /\ x = wa (bv_unsigned a + Z.of_nat i)).
Proof.
  induction bs as [|b0 bs IH]; intros m a x b H; cbn in H.
  - left; exact H.
  - destruct (IH _ _ _ _ H) as [H1 | (i & Hi & Hx)].
    + destruct (bv_eqb x a) eqn:E.
      * right. exists 0%nat. split; [cbn; lia|]. unfold bv_eqb in E. apply Z.eqb_eq in E.
        apply bv_eq. rewrite wa_unsigned. 2:{ pose proof (bv_unsigned_in_range 64 a); unfold bv_modulus in *; cbn [Z.of_nat]; lia. }
        cbn [Z.of_nat]. lia.
      * left; exact H1.
    + right. exists (S i). split; [cbn; lia|]. rewrite Hx. unfold wa. apply bv_eq.
      rewrite !Z_to_bv_unsigned, bv_add_unsigned. change (bv_unsigned (1:word)) with 1%Z.
      unfold bv_wrap. rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma store_ok_wview : forall m a j i, store_ok segs m a j = true -> (i < j)%nat ->
  wview segs m (wa (bv_unsigned a + Z.of_nat i)) <> None.
Proof.
  intros m a j. revert a. induction j as [|j IH]; intros a i Hs Hi; [lia|].
  cbn [store_ok] in Hs. destruct (wview segs m a) eqn:E; [|discriminate].
  destruct i as [|i].
  - replace (wa (bv_unsigned a + Z.of_nat 0)) with a. { rewrite E. discriminate. }
    unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned. cbn [Z.of_nat]. rewrite Z.add_0_r, bv_wrap_small; [reflexivity|apply bv_unsigned_in_range].
  - specialize (IH (a + 1) i Hs ltac:(lia)).
    replace (wa (bv_unsigned a + Z.of_nat (S i))) with (wa (bv_unsigned (a + 1) + Z.of_nat i)); [exact IH|].
    unfold wa. apply bv_eq. rewrite !Z_to_bv_unsigned, bv_add_unsigned. change (bv_unsigned (1:word)) with 1%Z.
    unfold bv_wrap. rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma wview_not_ro : forall m a, wview segs m a <> None -> m a = None -> ro_addr a = false.
Proof.
  intros m a H Hm. unfold wview, ro_addr in *. rewrite Hm in H.
  destruct (find_segment segs (bv_unsigned a) 1) as [seg|]; [|reflexivity].
  destruct (seg_writable seg); [reflexivity|]. exfalso; apply H; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma mem_inv_store : forall m a bs,
  mem_inv m -> store_ok segs m a (length bs) = true -> mem_inv (write_to_mem m a bs).
Proof.
  intros m a bs Hinv Hok x b Hx.
  destruct (write_to_mem_some _ _ _ _ _ Hx) as [H | (i & Hi & ->)].
  - exact (Hinv _ _ H).
  - pose proof (store_ok_wview _ _ _ _ Hok Hi) as W.
    destruct (m (wa (bv_unsigned a + Z.of_nat i))) eqn:E.
    + exact (Hinv _ _ E).
    + exact (wview_not_ro _ _ W E).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition ro_byte (a : Z) (b : byte) : Prop :=
  seg_rom segs (wa a) = Some b /\ ro_addr (wa a) = true.

Lemma mem_inv_ro_read : forall m a b,
  mem_inv m -> ro_byte a b -> mrd m (wa a) = Some b.
Proof.
  intros m a b Hinv [Hro Hnw]. unfold mrd. destruct (m (wa a)) eqn:E.
  - exfalso. pose proof (Hinv _ _ E). congruence.
  - exact Hro.
Qed.

Fixpoint ro_bytes (a : Z) (bs : list byte) : Prop :=
  match bs with
  | [] => True
  | b :: bs' => ro_byte a b /\ ro_bytes (a + 1) bs'
  end.

Lemma ro_bytes_nth : forall bs a i b, ro_bytes a bs -> nth_error bs i = Some b -> ro_byte (a + Z.of_nat i) b.
Proof.
  induction bs as [|x bs IH]; intros a i b H Hn; [destruct i; discriminate|].
  destruct H as [H1 H2]. destruct i as [|i]; cbn in Hn.
  - inversion Hn; subst. rewrite Z.add_0_r. exact H1.
  - replace (a + Z.of_nat (S i))%Z with (a + 1 + Z.of_nat i)%Z by lia. apply IH; assumption.
Qed.

Lemma ro_bytes_at : forall m a bs,
  mem_inv m -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  ro_bytes a bs -> bytes_at m a bs.
Proof.
  intros m a bs Hinv Ha Hl H. split; [lia|]. split; [lia|].
  intros i Hi. destruct (nth_error bs i) eqn:E. 2:{ apply nth_error_None in E; lia. }
  apply mem_inv_ro_read; [assumption|]. eapply ro_bytes_nth; eassumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma bytes_at_app : forall m a bs1 bs2,
  bytes_at m a (bs1 ++ bs2) <-> bytes_at m a bs1 /\ bytes_at m (a + Z.of_nat (length bs1)) bs2.
Proof.
  intros m a bs1 bs2. unfold bytes_at. rewrite app_length. split.
  - intros (Ha & Hl & H). repeat split; try lia.
    + intros i Hi. rewrite (H i) by lia. rewrite nth_error_app1 by lia. reflexivity.
    + intros i Hi. replace (a + Z.of_nat (length bs1) + Z.of_nat i)%Z with (a + Z.of_nat (length bs1 + i))%Z by lia.
      rewrite (H (length bs1 + i)%nat) by lia. rewrite nth_error_app2 by lia. f_equal. lia.
  - intros ((Ha & Hl1 & H1) & (Ha2 & Hl2 & H2)). repeat split; try lia.
    intros i Hi. destruct (Nat.ltb_spec0 i (length bs1)).
    + rewrite nth_error_app1 by lia. apply H1. lia.
    + rewrite nth_error_app2 by lia. rewrite <- (H2 (i - length bs1)%nat) by lia. f_equal. f_equal. lia.
Qed.

Lemma bytes_at_nil : forall m a, (0 <= a <= 2^64)%Z -> bytes_at m a [].
Proof. intros. split; [lia|]. split; [cbn; lia|]. intros i Hi; cbn in Hi; lia. Qed.

Lemma bytes_at_bound : forall m a bs, bytes_at m a bs -> (0 <= a /\ a + Z.of_nat (length bs) <= 2^64)%Z.
Proof. intros m a bs (Ha & Hl & _). lia. Qed.

Lemma bytes_at_ext : forall m a bs bs', bytes_at m a bs -> bs = bs' -> bytes_at m a bs'.
Proof. intros; subst; assumption. Qed.

End WithSegs.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition le8 (v : word) : list byte := word_to_le_bytes 8 v.
Definition le4 (v : word) : list byte := Z_to_le_bytes 4 (bv_unsigned v).
Definition le2 (v : word) : list byte := Z_to_le_bytes 2 (bv_unsigned v).
Definition le1 (v : word) : list byte := Z_to_le_bytes 1 (bv_unsigned v).

Lemma length_Z_to_le_bytes : forall n z, length (Z_to_le_bytes n z) = n.
Proof. induction n; intros; cbn; [reflexivity| now rewrite IHn]. Qed.
Lemma length_le8 : forall v, length (le8 v) = 8%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.
Lemma length_le4 : forall v, length (le4 v) = 4%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.
Lemma length_le2 : forall v, length (le2 v) = 2%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.
Lemma length_le1 : forall v, length (le1 v) = 1%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.

Lemma bytes_le_to_Z_to_le_bytes : forall n z, (0 <= z)%Z ->
  bytes_le_to_Z (Z_to_le_bytes n z) = (z mod 2 ^ (8 * Z.of_nat n))%Z.
Proof.
  induction n as [|n IH]; intros z Hz.
  - cbn. rewrite Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH by (apply Z.shiftr_nonneg; lia).
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 z) with (z mod 2^8)%Z.
    set (w := (8 * Z.of_nat (S n))%Z). set (w' := (8 * Z.of_nat n)%Z).
    assert (Hw : (w = w' + 8)%Z) by lia. assert (Hw' : (0 <= w')%Z) by lia.
    apply Z.bits_inj'. intros k Hk.
    rewrite Z.lor_spec, Z.shiftl_spec by lia.
    rewrite <- !Z.land_ones by lia. rewrite !Z.land_spec.
    destruct (Z.ltb_spec0 k 8).
    + rewrite (Z.testbit_neg_r _ (k - 8)) by lia. rewrite (Z.ones_spec_low 8) by lia.
      rewrite (Z.ones_spec_low w) by lia. rewrite orb_false_r. reflexivity.
    + rewrite (Z.ones_spec_high 8) by lia. rewrite andb_false_r. rewrite orb_false_l.
      rewrite Z.shiftr_spec by lia. replace (k - 8 + 8)%Z with k by lia.
      destruct (Z.ltb_spec0 k w).
      * rewrite !Z.ones_spec_low by lia. reflexivity.
      * rewrite !Z.ones_spec_high by lia. reflexivity.
Qed.

Lemma le_bytes_to_word_le8 : forall v : word, le_bytes_to_word (le8 v) = v.
Proof.
  intros v. unfold le_bytes_to_word, le8, word_to_le_bytes.
  rewrite bytes_le_to_Z_to_le_bytes by (apply bv_unsigned_in_range).
  apply bv_eq. rewrite Z_to_bv_unsigned. change (8 * Z.of_nat 8)%Z with 64%Z.
  pose proof (bv_unsigned_in_range 64 v) as Hr. unfold bv_modulus in Hr.
  rewrite Z.mod_small by lia. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma bytes_le_to_Z_le4 : forall v : word, bytes_le_to_Z (le4 v) = (bv_unsigned v mod 2^32)%Z.
Proof. intros. unfold le4. rewrite bytes_le_to_Z_to_le_bytes by apply bv_unsigned_in_range. reflexivity. Qed.
Lemma bytes_le_to_Z_le2 : forall v : word, bytes_le_to_Z (le2 v) = (bv_unsigned v mod 2^16)%Z.
Proof. intros. unfold le2. rewrite bytes_le_to_Z_to_le_bytes by apply bv_unsigned_in_range. reflexivity. Qed.
Lemma bytes_le_to_Z_le1 : forall v : word, bytes_le_to_Z (le1 v) = (bv_unsigned v mod 2^8)%Z.
Proof. intros. unfold le1. rewrite bytes_le_to_Z_to_le_bytes by apply bv_unsigned_in_range. reflexivity. Qed.

Lemma Z_to_bv8_mod : forall x y, (x mod 2^8 = y mod 2^8)%Z -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof. intros. apply bv_eq. rewrite !Z_to_bv_unsigned. change (bv_wrap 8 ?a) with (a mod 2^8)%Z. exact H. Qed.

Lemma shiftr_mod_mod8 : forall z k w, (0 <= k)%Z -> (k + 8 <= w)%Z ->
  (Z.shiftr (z mod 2^w) k mod 2^8 = Z.shiftr z k mod 2^8)%Z.
Proof.
  intros z k w Hk Hw. apply Z.bits_inj'. intros i Hi.
  rewrite <- !Z.land_ones by lia. rewrite !Z.land_spec, !Z.shiftr_spec by lia.
  rewrite Z.land_spec.
  destruct (Z.ltb_spec0 i 8).
  - rewrite !Z.ones_spec_low by lia. rewrite !andb_true_r. reflexivity.
  - rewrite (Z.ones_spec_high 8) by lia. rewrite !andb_false_r. reflexivity.
Qed.

Lemma mod_mod8_of_modw : forall z w, (8 <= w)%Z -> ((z mod 2^w) mod 2^8 = z mod 2^8)%Z.
Proof.
  intros z w Hw. pose proof (shiftr_mod_mod8 z 0 w ltac:(lia) ltac:(lia)) as H.
  rewrite !Z.shiftr_0_r in H. exact H.
Qed.

Lemma Z_to_le_bytes_mod : forall n z w, (8 * Z.of_nat n <= w)%Z ->
  Z_to_le_bytes n (z mod 2^w) = Z_to_le_bytes n z.
Proof.
  induction n as [|n IH]; intros z w Hw; [reflexivity|].
  cbn [Z_to_le_bytes]. f_equal.
  - apply Z_to_bv8_mod. apply mod_mod8_of_modw. lia.
  - rewrite !Z.shiftr_div_pow2 by lia.
    replace w with (8 + (w - 8))%Z at 1 by lia. rewrite Z.pow_add_r by lia.
    rewrite Z.rem_mul_r by lia.
    rewrite <- (IH (z / 2^8)%Z (w - 8)%Z) by lia. f_equal.
    rewrite Z.mul_comm, Z.div_add by lia. rewrite (Z.div_small (z mod 2^8)) by (apply Z.mod_pos_bound; lia).
    rewrite Z.add_0_l. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma store_bytes_8 : forall v : word, Z_to_le_bytes (width_bytes 64) (bv_unsigned v) = le8 v.
Proof. reflexivity. Qed.

Lemma store_bytes_4 : forall v : word, Z_to_le_bytes (width_bytes 32) (bv_unsigned (low32 v)) = le4 v.
Proof.
  intros. unfold le4, low32. cbn [width_bytes]. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 32 ?x) with (x mod 2^32)%Z. apply Z_to_le_bytes_mod. cbn; lia.
Qed.

Lemma store_bytes_2 : forall v : word, Z_to_le_bytes (width_bytes 16) (bv_unsigned (bv_extract 0 16 v)) = le2 v.
Proof.
  intros. unfold le2. cbn [width_bytes]. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 16 ?x) with (x mod 2^16)%Z. apply Z_to_le_bytes_mod. cbn; lia.
Qed.

Lemma store_bytes_1 : forall v : word, Z_to_le_bytes (width_bytes 8) (bv_unsigned (bv_extract 0 8 v)) = le1 v.
Proof.
  intros. unfold le1. cbn [width_bytes]. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 8 ?x) with (x mod 2^8)%Z. apply Z_to_le_bytes_mod. cbn; lia.
Qed.

(* [comment removed for export] *)
Definition zx32 (v : word) : word := Z_to_bv 64 (bv_unsigned v mod 2^32).
Definition sx32 (v : word) : word := Z_to_bv 64 (bv_swrap 32 (bv_unsigned v)).
Definition zx16 (v : word) : word := Z_to_bv 64 (bv_unsigned v mod 2^16).
Definition sx16 (v : word) : word := Z_to_bv 64 (bv_swrap 16 (bv_unsigned v)).
Definition zx8 (v : word) : word := Z_to_bv 64 (bv_unsigned v mod 2^8).
Definition sx8 (v : word) : word := Z_to_bv 64 (bv_swrap 8 (bv_unsigned v)).
Definition zxb (b : byte) : word := Z_to_bv 64 (bv_unsigned b).
Definition sxb (b : byte) : word := Z_to_bv 64 (bv_signed b).

Lemma zext_small : forall n (b : bv n) , zext 64 b = Z_to_bv 64 (bv_unsigned b).
Proof. intros. reflexivity. Qed.
Lemma sext_small : forall n (b : bv n), sext 64 b = Z_to_bv 64 (bv_signed b).
Proof. intros. reflexivity. Qed.

Lemma extract_low_mod : forall n (w : word), (0 < n)%N -> bv_unsigned (bv_extract 0 n w) = (bv_unsigned w mod 2^(Z.of_N n))%Z.
Proof. intros. rewrite bv_extract_unsigned, Z.shiftr_0_r. reflexivity. Qed.

Lemma signed_of_extract : forall n (w : word), (0 < n)%N ->
  bv_signed (bv_extract 0 n w) = bv_swrap n (bv_unsigned w).
Proof.
  intros. unfold bv_signed. rewrite extract_low_mod by assumption. unfold bv_swrap.
  f_equal. unfold bv_wrap, bv_modulus. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma le_bytes_to_word_le4 : forall v : word, bv_unsigned (le_bytes_to_word (le4 v)) = (bv_unsigned v mod 2^32)%Z.
Proof.
  intros. unfold le_bytes_to_word. rewrite Z_to_bv_unsigned, bytes_le_to_Z_le4.
  apply bv_wrap_small. unfold bv_modulus. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^32)). lia.
Qed.
Lemma le_bytes_to_word_le2 : forall v : word, bv_unsigned (le_bytes_to_word (le2 v)) = (bv_unsigned v mod 2^16)%Z.
Proof.
  intros. unfold le_bytes_to_word. rewrite Z_to_bv_unsigned, bytes_le_to_Z_le2.
  apply bv_wrap_small. unfold bv_modulus. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^16)). lia.
Qed.
Lemma le_bytes_to_word_le1 : forall v : word, bv_unsigned (le_bytes_to_word (le1 v)) = (bv_unsigned v mod 2^8)%Z.
Proof.
  intros. unfold le_bytes_to_word. rewrite Z_to_bv_unsigned, bytes_le_to_Z_le1.
  apply bv_wrap_small. unfold bv_modulus. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^8)). lia.
Qed.
Lemma le_bytes_to_word_byte : forall b : byte, bv_unsigned (le_bytes_to_word [b]) = bv_unsigned b.
Proof.
  intros. unfold le_bytes_to_word. cbn [bytes_le_to_Z]. rewrite Z.shiftl_0_l, Z.lor_0_r, Z_to_bv_unsigned.
  apply bv_wrap_small. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. lia.
Qed.

Lemma load_u64 : forall v : word, bv_extract 0 64 (le_bytes_to_word (le8 v)) = v.
Proof.
  intros. rewrite le_bytes_to_word_le8. apply bv_eq. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma zext_extract_le4 : forall v : word, zext 64 (bv_extract 0 32 (le_bytes_to_word (le4 v))) = zx32 v.
Proof.
  intros. rewrite zext_small. unfold zx32. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_le4.
  change (Z.of_N 32) with 32%Z. apply Z.mod_mod. lia.
Qed.
Lemma zext_extract_le2 : forall v : word, zext 64 (bv_extract 0 16 (le_bytes_to_word (le2 v))) = zx16 v.
Proof.
  intros. rewrite zext_small. unfold zx16. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_le2.
  change (Z.of_N 16) with 16%Z. apply Z.mod_mod. lia.
Qed.
Lemma zext_extract_le1 : forall v : word, zext 64 (bv_extract 0 8 (le_bytes_to_word (le1 v))) = zx8 v.
Proof.
  intros. rewrite zext_small. unfold zx8. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_le1.
  change (Z.of_N 8) with 8%Z. apply Z.mod_mod. lia.
Qed.
Lemma sext_extract_le4 : forall v : word, sext 64 (bv_extract 0 32 (le_bytes_to_word (le4 v))) = sx32 v.
Proof.
  intros. rewrite sext_small. unfold sx32. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_le4.
  unfold bv_swrap. f_equal. unfold bv_wrap, bv_modulus. change (Z.of_N 32) with 32%Z. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma sext_extract_le2 : forall v : word, sext 64 (bv_extract 0 16 (le_bytes_to_word (le2 v))) = sx16 v.
Proof.
  intros. rewrite sext_small. unfold sx16. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_le2.
  unfold bv_swrap. f_equal. unfold bv_wrap, bv_modulus. change (Z.of_N 16) with 16%Z. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma sext_extract_le1 : forall v : word, sext 64 (bv_extract 0 8 (le_bytes_to_word (le1 v))) = sx8 v.
Proof.
  intros. rewrite sext_small. unfold sx8. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_le1.
  unfold bv_swrap. f_equal. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8%Z. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma zext_extract_byte : forall b : byte, zext 64 (bv_extract 0 8 (le_bytes_to_word [b])) = zxb b.
Proof.
  intros. rewrite zext_small. unfold zxb. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_byte.
  apply Z.mod_small. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. change (Z.of_N 8) with 8%Z in *. lia.
Qed.
Lemma sext_extract_byte : forall b : byte, sext 64 (bv_extract 0 8 (le_bytes_to_word [b])) = sxb b.
Proof.
  intros. rewrite sext_small. unfold sxb. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_byte.
  reflexivity.
Qed.

Lemma le1_zxb : forall b : byte, le1 (zxb b) = [b].
Proof.
  intros. unfold le1, zxb. cbn [Z_to_le_bytes]. f_equal. apply bv_eq.
  pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in H.
  rewrite !Z_to_bv_unsigned, (bv_wrap_small 64) by (unfold bv_modulus; lia).
  apply bv_wrap_small. unfold bv_modulus; lia.
Qed.
