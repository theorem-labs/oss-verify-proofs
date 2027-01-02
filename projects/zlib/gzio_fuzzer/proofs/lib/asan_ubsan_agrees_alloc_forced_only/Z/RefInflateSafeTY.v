(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeTY.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateSafeTY () := KReplay.lz_vm "##`,I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z8Inftrees5ItCtx00!t,z4ItSt00C!t+p@RefInflateSafeTY4ty32C!v?zt_tbl!u7~!u7&16!u7z6t_workI47Corelib4Init9Datatypes4bool00!sF=prod!sF/7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltb!sC=add!ulq6ZIface7arr_get!y&}symK!v0?2!sD=8positive03!tnz8it_match!t-z4x_tyK!yGA1!v=@1!yG>eb!y&x5wrap8!w8~extra!uN=sub!tKz7it_base!z1G!zVH1!#8\y6ItStep00C!yR<and!#36=eq!y2y6wrap!#7${7t_coun!#4<}len!t'{x_maxK!x~~ep02!t-z!#?d$1!z+=neg!}K{<it_incr_back!#=q|huff!|><4land!|?}!#BR{6x_lens!t+z:!t+%_ofs!w^}next!t+}curr!t+}drop!#4Z}ow!u1}use!{Wy5shl!{Vs!#F'-s!#F'{7it_fil!#L1q<!#L-&tate9code_p!#5?}x_roo!|_|x_mas!u2{=it_not_enough!#7R;6shiftl!tSz@it_subtable_curr!#=h~ep!#LH{5t_min!u3~tep01!}@{x_!wG$!#Sq15Logic3and!#Xw~afeTY:!~j&_ty!t8~feTY<!~q+!#P94!ug-1!tU~feTY8ty32!#6[~it_step".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Strategy 100 [inflate_fast inflate_table it_step it_loop it_fill it_sort NEEDBITS_k DECODE_k codelens_while lenlens_while1 lenlens_while2].

Lemma iterZ_ind2 : forall {A B} (P : A -> Prop) (Q : B -> Prop) (step : A -> A + B) (dflt : A -> B),
  (forall a, P a -> match step a with inl a' => P a' | inr b => Q b end) ->
  (forall a, P a -> Q (dflt a)) ->
  forall n a, P a -> Q (iterZ n step dflt a).
Proof.
  intros A B P Q step dflt Hs Hd n a Ha. rewrite iterZ_nat.
  revert a Ha. generalize (Z.to_nat n) as k. induction k as [|k IH]; intros a Ha; cbn [iterK_nat].
  - exact (Hd a Ha).
  - pose proof (Hs a Ha) as H. destruct (step a) as [a'|b]; [exact (IH a' H) | exact H].
Qed.

Lemma loopZ_ind : forall {A} (P : A -> Prop) (step : A -> bool * A),
  (forall a, P a -> P (snd (step a))) ->
  forall n a, P a -> P (loopZ n step a).
Proof.
  intros A P step Hs n a Ha. unfold loopZ.
  apply (iterZ_ind2 P P); [|intros a0 H0; exact H0|exact Ha].
  intros a0 H0. pose proof (Hs a0 H0) as H1. destruct (step a0) as [c a1]. cbn [snd] in H1. destruct c; exact H1.
Qed.

Lemma forZ_ind : forall {A} (P : A -> Prop) lo hi (body : Z -> A -> A),
  (forall i a, P a -> P (body i a)) -> forall a, P a -> P (forZ lo hi body a).
Proof.
  intros A P lo hi body Hb a Ha. unfold forZ.
  apply (loopZ_ind (fun ia : Z * A => P (snd ia))); [|cbn [snd]; exact Ha].
  intros [i x] Hx. cbn [snd] in Hx. destruct (i <? hi); cbn [snd]; [apply Hb; exact Hx | exact Hx].
Qed.

Definition ty16 (a : arr) : Prop := forall i, 0 <= arr_get a i < 2 ^ 16.
Definition ty32 (a : arr) : Prop := forall i, 0 <= arr_get a i < 2 ^ 32.

Lemma ty16_set : forall a i v, ty16 a -> 0 <= v < 2 ^ 16 -> ty16 (arr_set a i v).
Proof. intros a i v H Hv j. rewrite arr_get_set. destruct (_ && _); [exact Hv | apply H]. Qed.
Lemma ty32_set : forall a i v, ty32 a -> 0 <= v < 2 ^ 32 -> ty32 (arr_set a i v).
Proof. intros a i v H Hv j. rewrite arr_get_set. destruct (_ && _); [exact Hv | apply H]. Qed.
Lemma wrap16_ty : forall z, 0 <= wrap16 z < 2 ^ 16.
Proof. intros z. pose proof (wrap16_range z). change (2 ^ 16) with 65536 in *. lia. Qed.
Lemma code_pack_ty : forall op bits val, 0 <= code_pack op bits val < 2 ^ 32.
Proof.
  intros op bits val. unfold code_pack.
  pose proof (wrap8_range op). pose proof (wrap8_range bits). pose proof (wrap16_range val).
  change (2 ^ 8) with 256 in *. change (2 ^ 16) with 65536 in *. change (2 ^ 32) with 4294967296. lia.
Qed.
Lemma ty16_init : forall g base n, ty16 (iarr_u16_of g base n).
Proof.
  intros g base n i. unfold iarr_u16_of. rewrite arr_get_init. unfold init_u16.
  pose proof (wrap8_range (g (base + 2 * i))). pose proof (wrap8_range (g (base + 2 * i + 1))).
  change (2 ^ 8) with 256 in *. change (2 ^ 16) with 65536. lia.
Qed.
Lemma ty32_init : forall g base n, ty32 (iarr_u32_of g base n).
Proof.
  intros g base n i. unfold iarr_u32_of. rewrite arr_get_init. unfold init_u32, init_u16.
  pose proof (wrap8_range (g (base + 2 * (2 * i)))). pose proof (wrap8_range (g (base + 2 * (2 * i) + 1))).
  pose proof (wrap8_range (g (base + 2 * (2 * i + 1)))). pose proof (wrap8_range (g (base + 2 * (2 * i + 1) + 1))).
  change (2 ^ 8) with 256 in *. change (2 ^ 32) with 4294967296. lia.
Qed.

Lemma it_fill_ty : forall here incr huff drop next fill tbl,
  0 <= here < 2 ^ 32 -> ty32 tbl -> ty32 (it_fill here incr huff drop next fill tbl).
Proof.
  intros here incr huff drop next fill tbl Hh Ht. unfold it_fill.
  apply (loopZ_ind (fun ft : Z * arr => ty32 (snd ft))); [|cbn [snd]; exact Ht].
  intros [fl tb] H. cbn [snd] in H. cbv zeta. destruct (negb _); cbn [snd]; apply ty32_set; assumption.
Qed.

Lemma it_step_ty : forall x st, ty32 (t_tbl st) -> ty16 (t_work st) ->
  match it_step x st with
  | ItCont st' | ItBreak st' | ItFail st' => ty32 (t_tbl st') /\ ty16 (t_work st')
  end.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefInflateSafeTY ()) [] "##qPp%1p%2p%3p'2g0000g001Og002mS10g004QS11f0O1O1S12g005nS13g007RS14f1O1O1g0090S15g009PS16g00:0S17Q17O2S18g00:NS19g00:kS1:g00;HS1;Q17Q14f2!sh$<eS1<f2O1O3S1=g00>BS1>g00>`S1?O1O2g00?Eg00@eS1@f3!ta%A!s>$BAS1B!su$7g00BaS1CQ1=O4Q15Q!tN$C?Q1AQ1=O2Q!sO-C\S1Dg00E7Q!sx%!t],FWS1EQ1=Q1AO2S1FO3!s=$G4!sP1Q!s@$4!s{+Q!u%$HSS1GQ!s%-g00I8Q!u=$!s$-Q1CO4n010!s#$20000!s401Q18Q16!t}+I]S1Hp-0!s:+Q1Hf0!uZ$Hg00K=S1Ig00K[S1Jg00L8S1KQ1EQ!w0$g00MTS1Lf6!u?$O3S1Mf6O1O3Q1>!ti%2O1S1NQ1CO2S1OQ1JQ!sI%g00PPS1Pf7O1O2S1Q!w:$QmS1Rg00SMS1S!tS$7g00TkS1TQ!tN$UIS1Ug00VmS1Vf6O1!su&O2S1W!t4$O1Q!x|$XKS1XQ!sK'EQ1W!tb-2Q1WO2Q1C!vH1S1Yg00XiS1ZQ1:Q1<!sc%!uA/[!td%Q1IQ1OQ1TQ1QO1O2!v-+ZES1\f7!tT'[cS1]!s5%!zY'!sy$[O3O2O3!u4&!tT3^g00]ES1_!vH&^cS1`!s2&`AS1a!s2&a_S1b!s2&c<S1c!s2&dZS1d!u-'Q!sa%O2S1eg00f5S1f!tY$L!v^-Q1NO4S1gg00gRS1hg00i1S1if1Q1D!v]$!sM&a!sr'jO1f0O3Q!t7/jO2!w8+!sO$Q!u9%Q1eQ11!s`$7S1k!u|&O<S1lO1!z&%!vo$9g00jVS1m!vP%^O2!w$$JQ1XQ!wa$l4S1n!yI'oQ1bQ1lO1S1pO2!wL%!zu&mRS1qQ1@!sn%!x;%c!sR$g00o7S1r!u''g00oWS1sQ1gQ1^!xK'JQ1a!t%&t!yl$Q!tb't!|\1S1uQ!{'&4S1vO2!y<%wO2g011?S1xQ1SQ1YQ1[!t,$:Q1_!tV&12_S1y!t4&zO2S1{Q1vQ1uQ1pQ1wQ1z!tb$kQ14!sK$O<S1|!s_$4<S1}!s~1!sa+o!sa$yQ1|O1!sf$!xZ%k!zM$15\S1~!u?%oO2Q1i!s]$!uQ&E!sm$!sE$O2!#40$4!sn$O<!za0101Q1}!tb$!s<1i203brkn0112!s;-11xi227here_opi238!s1$valn2001121000121122123g017;S20Q12Q13Q14!#8w$O2S21Q!s%$i243st'n!sa'310124!s',f0!#54&17VQ!{&1!u_$a!yX&22O1S23f0O3S24!{0/22O2S25Q1V!sX-Q1_!s,%!|i0!sq&6Q11f7!we$9@S27f1Q!t$%f6O9Q10Q1hQ24Q!sz;!sf+O7S28O1!{u$JQ!#6j,Q1Lf!s?$Mf8!#6`2!za&J!sC&Q1Pf9!#5>&5!{{%p-!#7{%f0Q1RQ!#6\&!|n'UQ1Vf:!t,%:!uH%9!#6M+!}6$!sF&EQ29!#6H/29!#6H62:!}-'<!s^%!#6C,2;!#6C,!u[4!tT-!#9=02<!u^&!u%%!sI$Q1Pf;!sF%!#7'&Q1\f;!u,&]!s0%!#6y&:O1Q2;!#6y+:!#6y32=Q1_!t#%`!s,%a!s,%b!s,%c!s,%!xp0!vN&>!|z'!u9/Q2<O4S2?Q1hQ1if4!zH,!t',O2S2@O1f3!#6L02@!#6L$!tT/!ti%2>Q11!s`$7S2A!uO&O<S2BO!#6L/Q1m!uv$2=!#6G-2:Q1n!vS%S2CQ1bQ2BO1S2D!#6B-Q!#6=$!v\$!#6=&!t,%!#68'Q1sQ2?Q2=!#63/!sr%E!#63'!tN$E!#6312F!w~'4S2G!#63%2HO2S2IQ!#61$2:Q2;!t'$:Q1_!tJ&y!t,&JO2S2KQ2GQ2FQ2DQ2HQ2J!t[$AQ14!sK&LO<S2MO!#4Z$!sw-!s_,CQ2H!s{$MO1Q2?!x-&2A!tB$~!u1%!u=$iQ2G!uC'1EQ2K!sE&!#5}+2M!#5}:2B!s<3!#5v0Q!#5,&!#4~=g01:lS2N!#3N%1if3!y_,9!y6%!~O$S2OO1f2!y_2O!y_%!sO,Q1_!s,%!{-0!sh&PQ11!s2$7S2QO1!#7'%9O1O1f1f7O4Q20!tW$1!#3L8!t#$M!st'R!#3L39!vc&R!#3L0R!#3L7S!#3L+!s^$!~m/T!#3L>!tT-!#3L1U!#3L1!sP$P!}?%!#3L0:!u,&]!s0%!#3L&9O1Q2T!#3L+9!#3L4V!w$+`!w=0b!s,%c!sj%P!#38+!t},Q2UO4Q2Q!w;'<S2W!#IO$3!z#$!s3$O2e!~A,!~q$V!~A0SQ1n!uH%!~>$W!uR,!#8]6!~O-<O!#Af-!xM7!{j$M!#3F&X!xM4!|2'X!xM1X!xM8Y!xM,;!xM3Z!xM?!tT-!xM2[!xM2!sP$Pf<!xM5<!xM+<!xM/!~U$Z!xM,;!xM5\Q1_!t#%`!s,%a!s,%b!s,%c!s,%!|k0!vN&]!xa,!u9,Q2[O4S2^!~:&5!~:,!t',O2S2_O1f4!~:2_!~:%!tT/!ti%2]Q11!s`$7S2`!uO&O<S2aO!#7l3^Q2\!#7l0aO1S2b!#7l'<O1Q2b!#7l2c!vw'4S2d!#7l&eO2!#7i&YQ2Z!t$$!#7i$!tG$y!t&&fO2S2gQ2dQ2c!zb$aO1Q2eQ2f!t]$`!{R$a!u$%hO!#7k'!sy'!sa,XQ2YQ1n!xO%S2iQ2e!t4$hO1Q2^!#7z&`!#7z%!u?$iO2S2jQ1iQ2d!uT'1EQ2g!sH&O2S2kO3S2lO4S2m!tY$hO1S2nO<S2o!#847a!s<4!#7~EQ2I!}H9x!}29!tw$M!tq'p!}24!u?'p!}21p!}28q!}2,!s^$!|S/r!}2?!tT-!}22s!}22!sP$Pf=!}25=!u,&]!s0%!}2'!we$r!}2,<!}25t!ye&1SQ2qQ2rQ2tQ1_!t9%`!s,%a!s,%b!s,%c!s,%!}D0!v`&u!}D,!uK,Q2sO4S2v!}D&6!}D,!t',O2S2wO1f5!}D2w!}D%!tT/!ti%2uQ11!s`$7S2x!ua&O<S2yO!{{%yO1S2zO2S2{!}I$v!uN$!}I/!sH$|!}I+=O1Q2|!}I3}!w6'4S2~Q2}!|i$!t2$!#CL'!s4$!~^,2~!}p&30Q2z!tG$x!{X$y!to$31O!}3+!w5'2{Q!t'&XQ2qQ1n!xP%S32Q30Q1yQ!s[$2v!}3'x!}3&=O1Q32O!#B/$~!u;'1EQ2{!sE&!#B/+31!#B/7!|cHNQ10Q2`O!#@J&;O1O1S33f3f9!#@M-2h!#<G&2nO1O2e!sa'mO1Q33g01;GQ2`Q2jQ2lf3Q27!#37,2kO3O5!sw2o!#=@-o!#=@%i251b!u#$501!u>%pB2125!t='A!tx+:O1O1f2f8!s|0B!tu+L!sw$!sr7!s:7i261F!s1$6!#3g-!~497!{g%7!~4434!#`L$35!~4&!sP$Pf8!xb%6O2!#P_;!sz-2S37!#4^3!#Vu%37!#4^/37!#4^638!#4^+!s^$!tq/9!#4^+35Q1TQ36!#3v08!tE&]!s0%!#3v&7O1Q39!#3v+7!#3v33:!#UM'`!#Tf/b!s,%c!#Tm'f!vg4Q34O4S3;Q28!t;&O<S3!~t$!#Nc08O1Q3:!#68+XQ38Q1n!w%'=Q1bQ3<O1S3>O!#Nc4!uH$!~='!t,%!#=u/3;Q3:!#3R/!sr%?!#3R'!tN$?!#3R13@!xT'4S3A!#3'&B!#=u'38Q39!t$$:Q1_!tG&y!t&&!yG$DQ3AQ3@Q3>Q3BQ3CQ!v%'!sK$O<S3EO!#3c&!st+!s\,=Q3B!sx$EO1Q3;!#3T&8!#3T%!u'$=!#3T$3A!u='1EQ3D!sE&!#3T,E!#N]:3<!#N]bei274hvalpB0127i283hop!s3$8f1f0O2i291pi2:1z!#^/%901!#^/$:12:i2;1y!}\$;!}\%g01<of3f2O2!tLH<2Hw!t=$<i2=2Ht!s2$=i2>2s!s2%>!s+$1o").
Qed.

Lemma it_loop_ty : forall x codes st, ty32 (t_tbl st) -> ty16 (t_work st) ->
  match it_loop x codes st with inl st' | inr st' => ty32 (t_tbl st') /\ ty16 (t_work st') end.
Proof.
  intros x codes st Ht Hw. unfold it_loop.
  apply (iterZ_ind2 (fun st => ty32 (t_tbl st) /\ ty16 (t_work st))
                    (fun r : ItSt + ItSt => match r with inl st' | inr st' => ty32 (t_tbl st') /\ ty16 (t_work st') end));
    [| intros a Ha; exact Ha | split; assumption].
  intros a [Ha1 Ha2]. pose proof (it_step_ty x a Ha1 Ha2) as S. destruct (it_step x a); exact S.
Qed.

Lemma it_sort_ty : forall lens lens_ofs codes offs work, ty16 work -> ty16 (snd (it_sort lens lens_ofs codes (offs, work))).
Proof.
  intros lens lens_ofs codes offs work Hw. unfold it_sort.
  apply (forZ_ind (fun ow : arr * arr => ty16 (snd ow))); [|cbn [snd]; exact Hw].
  intros i [o w] H. cbn [snd] in H. cbv zeta. destruct (negb _); cbn [snd]; [apply ty16_set; [exact H | apply wrap16_ty] | exact H].
Qed.

Theorem inflate_table_typed : forall ty lens lens_ofs codes tbl table bits work,
  ty32 tbl -> ty16 work ->
  let '(ret, tbl', toff, bits', work') := inflate_table ty lens lens_ofs codes tbl table bits work in
  ty32 tbl' /\ ty16 work'.
Proof.
  intros ty lens lens_ofs codes tbl table bits work Ht Hw. unfold inflate_table. cbv zeta.
  destruct (it_find_max _ =? 0).
  { split; [apply ty32_set; [apply ty32_set; [exact Ht|]|]; apply code_pack_ty | exact Hw]. }
  destruct (it_left_check _) as [lft|]; [|split; assumption].
  destruct ((0 <? lft) && _); [split; assumption|].
  lazymatch goal with |- context [it_sort ?l ?o ?n (?f, ?w)] =>
    pose proof (it_sort_ty l o n f w Hw) as SW; destruct (it_sort l o n (f, w)) as [offs' work1] end.
  cbn [snd] in SW.
  destruct (it_not_enough _ _); [split; assumption|].
  lazymatch goal with |- context [it_loop ?x ?n ?st] =>
    pose proof (it_loop_ty x n st ltac:(cbn [t_tbl]; exact Ht) ltac:(cbn [t_work]; exact SW)) as L;
    destruct (it_loop x n st) as [st'|st'] end.
  - destruct L as [L1 L2]. split; [|exact L2]. destruct (negb (t_huff st' =? 0)); [apply ty32_set; [exact L1 | apply code_pack_ty] | exact L1].
  - exact L.
Qed.

Definition ATY (s : inflate_state) : Prop := ty16 (is_lens s) /\ ty16 (is_work s) /\ ty32 (is_codes s).

Definition wof {A} (res : ares A) : iw := match res with ARun _ w => w | ALeave w => w | ARet _ w => w end.
Definition ATYr {A} (res : ares A) : Prop := ATY (w_s (wof res)).

Lemma ATY_same : forall s s', ATY s -> is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s -> ATY s'.
Proof. intros s s' H E1 E2 E3. unfold ATY. rewrite E1, E2, E3. exact H. Qed.

Section Rules.
  Context {A B : Type}.
  Lemma ATYr_bind : forall (m : AM A) (f : A -> AM B) w,
    ATYr (m w) -> (forall a w', ATY (w_s w') -> ATYr (f a w')) -> ATYr (abind m f w).
  Proof. intros m f w Hm Hf. unfold abind. unfold ATYr, wof in Hm. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
  Lemma ATYr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
    m w = ARun a w' -> ATYr (f a w') -> ATYr (abind m f w).
  Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
End Rules.

Lemma inflate_fast_arrs : forall w,
  is_lens (w_s (inflate_fast w)) = is_lens (w_s w) /\ is_work (w_s (inflate_fast w)) = is_work (w_s w)
  /\ is_codes (w_s (inflate_fast w)) = is_codes (w_s w).
Proof.
  intros [s c r]. unfold inflate_fast. cbn [w_s w_c w_r]. cbv zeta.
  lazymatch goal with |- context [iterZ ?n ?st ?d ?a] => generalize (iterZ n st d a); intros [f mm] end.
  destruct mm as [[md [mg|]]|]; cbn [w_s]; repeat split; reflexivity.
Qed.
Lemma fast_aty : forall w, ATY (w_s w) -> ATYr (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
Proof.
  intros w H. unfold ATYr, wof, amodify, LOAD. cbn [w_s wset_r].
  destruct (inflate_fast_arrs (RESTORE w)) as (E1 & E2 & E3).
  apply (ATY_same (w_s (RESTORE w))); [|exact E1|exact E2|exact E3].
  destruct w as [s c r]. unfold RESTORE. cbn [w_s w_c w_r]. cbn [w_s] in H. apply (ATY_same s _ H); reflexivity.
Qed.
Lemma restore_aty : forall w, ATY (w_s w) -> ATYr (amodify RESTORE w).
Proof. intros [s c r] H. unfold ATYr, wof, amodify, RESTORE. cbn [w_s w_c w_r]. cbn [w_s] in H. apply (ATY_same s _ H); reflexivity. Qed.

Ltac aty_arr :=
  first [ assumption
        | match goal with HA : ATY _ |- _ => first [exact (proj1 HA) | exact (proj1 (proj2 HA)) | exact (proj2 (proj2 HA))] end
        | apply ty16_set; [aty_arr | first [apply wrap16_ty | assumption]]
        | apply ty32_set; [aty_arr | first [apply code_pack_ty | assumption]]
        | apply ty16_init | apply ty32_init ].
Ltac aty_state := first [ assumption | unfold ATY; sacc; split; [aty_arr | split; aty_arr] ].

Ltac aty_known := fail.

Ltac aty_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- forall a w, ATY (w_s w) -> _ => intros ? ? ?
  | |- ATYr (ARun _ _) => unfold ATYr, wof; aty_state
  | |- ATYr (ALeave _) => unfold ATYr, wof; aty_state
  | |- ATYr (ARet _ _) => unfold ATYr, wof; aty_state
  | |- ATYr (abind (gs _) _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind (gr _) _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind (gc _) _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind aget _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind (BITS _) _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind HOLD _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind _ _ _) => apply ATYr_bind; [| repeat match goal with HA : ATY _ |- _ => clear HA end]
  | |- ATYr ((if ?b then _ else _) _) => destruct b
  | |- ATYr (if ?b then _ else _) => destruct b
  | |- ATYr ((match inflate_table ?ty ?l ?o ?n ?t ?tb ?b ?wk with _ => _ end) _) =>
      let IT := fresh "IT" in
      pose proof (inflate_table_typed ty l o n t tb b wk ltac:(aty_arr) ltac:(aty_arr)) as IT;
      destruct (inflate_table ty l o n t tb b wk) as [[[[? ?] ?] ?] ?]; destruct IT as [? ?]
  | |- ATYr (match inflate_table ?ty ?l ?o ?n ?t ?tb ?b ?wk with _ => _ end) =>
      let IT := fresh "IT" in
      pose proof (inflate_table_typed ty l o n t tb b wk ltac:(aty_arr) ltac:(aty_arr)) as IT;
      destruct (inflate_table ty l o n t tb b wk) as [[[[? ?] ?] ?] ?]; destruct IT as [? ?]
  | |- ATYr ((match ?x with _ => _ end) _) => destruct x
  | |- ATYr (match ?x with _ => _ end) => destruct x
  | |- ATYr (amodify RESTORE _) => apply restore_aty; aty_state
  | |- ATYr (amodify _ _) => apply fast_aty; aty_state
  | |- ATYr _ =>
      first [ aty_known
            | match goal with K : forall w0, ATY (w_s w0) -> ATYr _ |- _ => apply K; aty_state end
            | match goal with K : forall x w0, ATY (w_s w0) -> ATYr _ |- _ => apply K; aty_state end
            | match goal with K : forall x y w0, ATY (w_s w0) -> ATYr _ |- _ => apply K; aty_state end
            | match goal with K : forall x y z w0, ATY (w_s w0) -> ATYr _ |- _ => apply K; aty_state end
            | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                            set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                            PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
  end.
Ltac aty := repeat aty_step.

Lemma NEEDBITS_k_aty : forall k n w, ATY (w_s w) -> ATYr (NEEDBITS_k k n w).
Proof. induction k as [|k IH]; intros n w HA; cbn [NEEDBITS_k]; aty. Qed.
Lemma NEEDBITS_aty : forall n w, ATY (w_s w) -> ATYr (NEEDBITS n w).
Proof. intros n w HA. unfold NEEDBITS. apply NEEDBITS_k_aty. exact HA. Qed.

Lemma DECODE_k_aty : forall k p index need w, ATY (w_s w) -> ATYr (DECODE_k k p index need w).
Proof. induction k as [|k IH]; intros p index need w HA; cbn [DECODE_k]; aty. Qed.
Lemma DECODE1_aty : forall p n w, ATY (w_s w) -> ATYr (DECODE1 p n w).
Proof. intros p n w HA. unfold DECODE1. apply DECODE_k_aty. exact HA. Qed.
Lemma DECODE2_aty : forall p l w, ATY (w_s w) -> ATYr (DECODE2 p l w).
Proof. intros p l w HA. unfold DECODE2. apply DECODE_k_aty. exact HA. Qed.

Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  end.

Ltac aty_state ::= first [ assumption | unfold ATY; cbv delta [fixedtables]; sacc; split; [aty_arr | split; aty_arr] ].

Lemma lens_repeat_aty : forall copy len w, ATY (w_s w) -> ATYr (lens_repeat copy len w).
Proof.
  intros copy len w HA. unfold lens_repeat, us, ATYr, wof. cbn [w_s wset_s].
  lazymatch goal with |- context [loopZ ?n ?st ?a] =>
    assert (L : ty16 (fst (fst (loopZ n st a))));
    [ apply (loopZ_ind (fun x : arr * Z * Z => ty16 (fst (fst x))));
      [ intros [[l h] cp] H; cbn [fst] in H; destruct (negb (cp =? 0)); cbn [fst snd]; [apply ty16_set; [exact H | apply wrap16_ty] | exact H]
      | cbn [fst]; aty_arr ]
    | destruct (loopZ n st a) as [[l h] cp]; cbn [fst] in L ] end.
  aty_state.
Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  end.

Lemma arm_DONE_aty : forall w, ATY (w_s w) -> ATYr (arm_DONE w).
Proof. intros w HA. unfold arm_DONE. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  end.
Lemma arm_LENGTH_aty : forall w, ATY (w_s w) -> ATYr (arm_LENGTH w).
Proof. intros w HA. unfold arm_LENGTH. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  end.
Lemma arm_CHECK_aty : forall w, ATY (w_s w) -> ATYr (arm_CHECK w).
Proof. intros w HA. unfold arm_CHECK. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  end.
Lemma arm_LIT_aty : forall w, ATY (w_s w) -> ATYr (arm_LIT w).
Proof. intros w HA. unfold arm_LIT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  end.
Lemma arm_MATCH_aty : forall iv w, ATY (w_s w) -> ATYr (arm_MATCH iv w).
Proof. intros iv w HA. unfold arm_MATCH. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  end.
Lemma arm_DISTEXT_aty : forall iv w, ATY (w_s w) -> ATYr (arm_DISTEXT iv w).
Proof. intros iv w HA. unfold arm_DISTEXT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  end.
Lemma arm_DIST_aty : forall iv w, ATY (w_s w) -> ATYr (arm_DIST iv w).
Proof. intros iv w HA. unfold arm_DIST. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  end.
Lemma arm_LENEXT_aty : forall iv w, ATY (w_s w) -> ATYr (arm_LENEXT iv w).
Proof. intros iv w HA. unfold arm_LENEXT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  end.
Lemma arm_LEN_aty : forall iv w, ATY (w_s w) -> ATYr (arm_LEN iv w).
Proof. intros iv w HA. unfold arm_LEN. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  end.
Lemma arm_LEN__aty : forall iv w, ATY (w_s w) -> ATYr (arm_LEN_ iv w).
Proof. intros iv w HA. unfold arm_LEN_. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  end.
Lemma codelens_body_aty : forall w, ATY (w_s w) -> ATYr (codelens_body w).
Proof. intros w HA. unfold codelens_body. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  end.
Lemma codelens_while_aty : forall k w, ATY (w_s w) -> ATYr (codelens_while k w).
Proof. induction k as [|k IH]; intros w HA; cbn [codelens_while]; aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  end.
Lemma arm_CODELENS_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_CODELENS iv flush w).
Proof. intros iv flush w HA. unfold arm_CODELENS. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  end.
Lemma lenlens_while1_aty : forall k w, ATY (w_s w) -> ATYr (lenlens_while1 k w).
Proof. induction k as [|k IH]; intros w HA; cbn [lenlens_while1]; aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  end.
Lemma lenlens_while2_aty : forall k w, ATY (w_s w) -> ATYr (lenlens_while2 k w).
Proof. induction k as [|k IH]; intros w HA; cbn [lenlens_while2]; aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  end.
Lemma arm_LENLENS_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_LENLENS iv flush w).
Proof. intros iv flush w HA. unfold arm_LENLENS. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  end.
Lemma arm_TABLE_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_TABLE iv flush w).
Proof. intros iv flush w HA. unfold arm_TABLE. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  end.
Lemma arm_COPY_aty : forall w, ATY (w_s w) -> ATYr (arm_COPY w).
Proof. intros w HA. unfold arm_COPY. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  end.
Lemma arm_COPY__aty : forall w, ATY (w_s w) -> ATYr (arm_COPY_ w).
Proof. intros w HA. unfold arm_COPY_. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  end.
Lemma arm_STORED_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_STORED iv flush w).
Proof. intros iv flush w HA. unfold arm_STORED. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  end.
Lemma arm_TYPEDO_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_TYPEDO iv flush w).
Proof. intros iv flush w HA. unfold arm_TYPEDO. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  end.
Lemma arm_TYPE_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_TYPE iv flush w).
Proof. intros iv flush w HA. unfold arm_TYPE. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  end.
Lemma arm_DICT_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_DICT iv flush w).
Proof. intros iv flush w HA. unfold arm_DICT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  end.
Lemma arm_DICTID_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_DICTID iv flush w).
Proof. intros iv flush w HA. unfold arm_DICTID. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  end.
Lemma arm_HCRC_aty : forall w, ATY (w_s w) -> ATYr (arm_HCRC w).
Proof. intros w HA. unfold arm_HCRC. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  end.
Lemma name_like_aty : forall f w, ATY (w_s w) -> ATYr (name_like f w).
Proof. intros f w HA. unfold name_like. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  end.
Lemma arm_COMMENT_aty : forall w, ATY (w_s w) -> ATYr (arm_COMMENT w).
Proof. intros w HA. unfold arm_COMMENT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  end.
Lemma arm_NAME_aty : forall w, ATY (w_s w) -> ATYr (arm_NAME w).
Proof. intros w HA. unfold arm_NAME. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  end.
Lemma arm_EXTRA_aty : forall w, ATY (w_s w) -> ATYr (arm_EXTRA w).
Proof. intros w HA. unfold arm_EXTRA. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  end.
Lemma arm_EXLEN_aty : forall w, ATY (w_s w) -> ATYr (arm_EXLEN w).
Proof. intros w HA. unfold arm_EXLEN. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  end.
Lemma arm_OS_aty : forall w, ATY (w_s w) -> ATYr (arm_OS w).
Proof. intros w HA. unfold arm_OS. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  end.
Lemma arm_TIME_aty : forall w, ATY (w_s w) -> ATYr (arm_TIME w).
Proof. intros w HA. unfold arm_TIME. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  end.
Lemma arm_FLAGS_aty : forall w, ATY (w_s w) -> ATYr (arm_FLAGS w).
Proof. intros w HA. unfold arm_FLAGS. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  end.
Lemma arm_HEAD_aty : forall iv w, ATY (w_s w) -> ATYr (arm_HEAD iv w).
Proof. intros iv w HA. unfold arm_HEAD. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  end.
Lemma arm_BAD_aty : forall w, ATY (w_s w) -> ATYr (arm_BAD w).
Proof. intros w HA. unfold arm_BAD. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  | |- ATYr (arm_BAD _) => apply arm_BAD_aty; aty_state
  end.
Lemma arm_MEM_aty : forall w, ATY (w_s w) -> ATYr (arm_MEM w).
Proof. intros w HA. unfold arm_MEM. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  | |- ATYr (arm_BAD _) => apply arm_BAD_aty; aty_state
  | |- ATYr (arm_MEM _) => apply arm_MEM_aty; aty_state
  end.
Lemma arm_SYNC_aty : forall w, ATY (w_s w) -> ATYr (arm_SYNC w).
Proof. intros w HA. unfold arm_SYNC. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  | |- ATYr (arm_BAD _) => apply arm_BAD_aty; aty_state
  | |- ATYr (arm_MEM _) => apply arm_MEM_aty; aty_state
  | |- ATYr (arm_SYNC _) => apply arm_SYNC_aty; aty_state
  end.
Lemma dispatch_aty : forall iv flush w, ATY (w_s w) -> ATYr (dispatch iv flush w).
Proof. intros iv flush w HA. unfold dispatch. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  | |- ATYr (arm_BAD _) => apply arm_BAD_aty; aty_state
  | |- ATYr (arm_MEM _) => apply arm_MEM_aty; aty_state
  | |- ATYr (arm_SYNC _) => apply arm_SYNC_aty; aty_state
  | |- ATYr (dispatch _ _ _) => apply dispatch_aty; aty_state
  end.
