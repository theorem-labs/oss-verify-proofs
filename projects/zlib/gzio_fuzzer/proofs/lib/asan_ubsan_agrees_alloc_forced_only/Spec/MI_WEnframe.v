(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/openssl/bignum/proofs/lib/Spec/MI_WEnframe.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc KInv MI_Tree MI_Inv MI_Kit MI_Arith MI_Geom MI_List MI_Ext MI_Shadow
  MI_Pres1 MI_Pres2 MI_Read MI_WFree2 MI_WGroup MI_Cnt MI_TF2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_WEnframe () := KReplay.lz_vm "##F-K47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C46Stdlib5Lists4List7forallb!s\,7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec;MI_WEnframe6fold_f!t2t6MI_Cnt6zrangeK!uW?1!sD@2!sD=8positive!sKI3!wc9or!xED2K!s`;1!s@<2C5!x_&6ZArith6BinInt1Z3eqb!y~=prod00I!wVu!s>$6mstate!ykv!t/&4aptr!t'{:e!zs%_atK!v_A1!tQt9MI_WGroup3wrsC:!}J~2EF7ef_list!y[=subC!uz;3snd!#3Z=N00!s~=leb!|[G1C!{_78eq_ind_r!ti<4negb!y6{3wr8!{?}addC35stdpp6option;from_!s2%!uh<2id!#57=N!ziv!u$&5m_mem!t+{<get_meta_rec!ye=add!wX|UNIT!tH=mul!#46{get_strid!#:x@3!uq|wr16!t'{2IB!u-~3!#;_=opp!sC=div!sC<4land!sD<6shiftl!#6,<app!#=#<list!#>`>!sF$2!tKBr!sfB!#6M86!#6M$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition fold_f (s : Z) : bool := forallb (fun off => negb (s <? off) || ((0 <=? fold_off off s) && (fold_off off s <=? s))) (zrange 0 256).
Lemma fold_all : forallb fold_f (zrange 0 256) = true. Proof. ltac2:(KReplay.run1z (kr_t_MI_WEnframe ()) [] "##$Np%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg002@g002^g004Bg005ag006?g006]S12Q!s%7g007BO1!s$42O3Q11O3do").
Qed.

Lemma fold_off_le off slack : 0 <= off < 256 -> 0 <= slack -> 0 <= fold_off off slack <= slack.
Proof.
  intros Ho Hs. destruct (Z.ltb_spec slack off) as [LT|GE].
  - pose proof (forallb_zrange fold_f 0 256 slack fold_all ltac:(lia) ltac:(lia)) as H. unfold fold_f in H.
    pose proof (forallb_zrange _ 0 256 off H ltac:(lia) ltac:(lia)) as H2. cbn beta in H2.
    replace (slack <? off) with true in H2 by (symmetry; apply Z.ltb_lt; exact LT). cbn in H2.
    apply andb_true_iff in H2 as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. lia.
  - unfold fold_off. replace (slack <? off) with false by (symmetry; apply Z.ltb_ge; exact GE). lia.
Qed.

Lemma s_shadow_havoc p n st : 0 < n ->
  s_shadow (havoc p n st) = <[fst p := get_shadow (havoc p n st) (fst p)]> (s_shadow st).
Proof.
  intros Hn. unfold havoc at 1. replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; lia). unfold upd_shadow. cbn -[havoc get_shadow Z.add Z.mul Z.div Z.ltb].
  f_equal. unfold havoc. replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; lia). rewrite get_shadow_upd_shadow, N.eqb_refl. reflexivity.
Qed.

Lemma TKS_havoc p n st : snd p mod 16 = 0 -> 0 < n -> TKS st (s_tick st) -> TKS (havoc p n st) (s_tick st).
Proof.
  intros Al Hn TK rid sh. rewrite s_shadow_havoc by exact Hn.
  destruct (N.eq_dec rid (fst p)) as [->|NE]; [| rewrite lookup_insert_ne by congruence; apply TK].
  rewrite lookup_insert_eq. intros E. inversion E. subst sh. clear E.
  pose proof (sh_ticks_of st (fst p) TK) as [T1 T2].
  destruct (havoc_ticks p n st Hn ltac:(intros u hl Hu ch Hch; exact (T1 u hl ch Hu Hch)) (fst p)
              ltac:(intros u hl Hu ch Hch; exact (T1 u hl ch Hu Hch)) T2) as [A B].
  split; [| split; [intros u hl ch Hu Hch; exact (A u hl Hu ch Hch)| exact B]].
  rewrite havoc_cells by exact Hn. unfold get_shadow. destruct (s_shadow st !! fst p) as [sh0|] eqn:E0; cbn.
  - exact (proj1 (TK _ _ E0)).
  - intros o w t Ho. rewrite lookup_empty in Ho. discriminate.
Qed.

Lemma DOMS_havoc st0 p n st : 0 < n -> DOMS st0 st -> (exists r, s_regions st0 !! fst p = Some r /\ r_kind r = RKGroup) -> DOMS st0 (havoc p n st).
Proof.
  intros Hn D Hp rid sh. rewrite s_shadow_havoc by exact Hn.
  destruct (N.eq_dec rid (fst p)) as [->|NE]; [intros _; exact Hp|]. rewrite lookup_insert_ne by congruence. apply D.
Qed.

Lemma havoc_ctrl p n st : ctrl_eq st (havoc p n st) /\ s_tick (havoc p n st) = s_tick st.
Proof. unfold havoc. destruct (n <=? 0); [split; [apply ctrl_eq_refl| reflexivity]|]. split; [constructor; reflexivity| reflexivity]. Qed.

Section EF.
Variables (st : mstate) (g : aptr) (idx n off : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let gm := default (0%N, 0) (m_mem mr).
Let c : aptr := aadd gm (UNIT + stride * idx).
Let e : aptr := aadd c (stride - IB).
Let p0 : aptr := if off =? 0 then c else aadd c (UNIT * off).
Let res := snd e - snd p0 - n.
Let q := (snd p0 - (snd gm + UNIT)) / UNIT.

Definition ef_list : list (aptr * Z) :=
  (if negb (off =? 0) then [(aadd c (-2), off); (aadd (aadd c (-2)) 1, Z.shiftr off 8); (aadd c (-3), 224); (aadd p0 (-4), 0)] else [])
  ++ [(aadd p0 (-2), q); (aadd (aadd p0 (-2)) 1, Z.shiftr q 8); (aadd p0 (-3), idx)]
  ++ (if negb (res =? 0) then [(aadd e (- res), 0)] else [])
  ++ (if 5 <=? res then [(aadd e (-4), res); (aadd (aadd e (-4)) 1, Z.shiftr res 8); (aadd (aadd e (-4)) 2, Z.shiftr res 16); (aadd (aadd e (-4)) 3, Z.shiftr res 24); (aadd e (-5), 0)] else [])
  ++ [(aadd p0 (-3), Z.land idx 31 + Z.shiftl (if 5 <=? res then 5 else res) 5)].

Lemma enframe_at_eq : enframe_at st g idx n off = (wrs ef_list st, p0).
Proof.

  ltac2:(KReplay.run1z (kr_t_MI_WEnframe ()) [] "#$BUp%1p%2p%3p'2g000JS10Q10g007gS11g001JS12Q10f0g000jS13O3Q!s8,8AS14O3O2S15!s7%a!sD%Q13Q!sR,!s4$4O3g0000S16!s9%O2!s8$9;!sK'4!sY04!sY$Q!sT&4O2O3i201bn01120000!s'$pB0120!sI$5pB112!tg%9US17p,3offg005aS18O2S19O1Q11!t0'9!t>$S1:!s7-4O3S1;O2!sM$:Q1;Q12g00:2S1<g00:RS1=g00<3S1>O2S1?g00=Pp,2stp,1gp,3idxp,1n!tK%O5g00?3S1@Q1=Q1>g00?SS1Ag00A2!s\$O2p,2p0O!tG$Bf0Q1:f3Q17g00BZS1CQ1Cg00C7S1Dg00CTS1Eg002@S1Fp,1eO3Q1DQ1EQ1F!sn%3O2p,1nO2S1GQ!ul%HO1S1I!uo-H!uo&J!s7-!tN$KO2S1L!sP$JQ1KQ!t_%Jf6g00D2S1Mg006?S1Ng00DOS1Og006]S1Pg007BS1QO1O1S1RO1S1SQ1GO2S1TO1S1U!tL-T!tL&V!s7-!tL$WO2S1X!sP$VQ1W!tL&Vg00E4S1Y!y_'0!s^$?Q1<!vr%!s2$0Q!wQ$ERS1Zf0O1Q!w8-F0S1[g00GLS1\Q!s%$g00Hi!sh$EQ1FO2S1]Q1]g00IDQ1]!se&EQ1Fg00I`Q18O4g00J>g00K\!x\+O2S1^O1O5S1_g00MAS1`g00M^S1ag00O;S1bg00OXQ1^O1S1c!y5%O2O2O2S1dQ1bQ1a!y@&!s9$eg00Q;S1fQ1P!s%$!vp&gO1S1hO2S1iQ18Q1[!u=$dQ1fQ1O!sL+jO2S1kQ1N!sd'!s%+O!sM/lO1!s$,S1mg00QYS1n!sz-!tH,oO2S1p!tr%!zo%3O!x,$qQ1eO4S1r!w1+!sE$Q1dO4S1sn010!s#$20100!sJ+!w|'F!s+$0!s5+O2S1tQ1MQ1SQ!{[$!{=+!td'CQ1cg00S6!vH%uO3S1v!sL+f0O3S1w!{c,xO2!tC'F!vN'u!uR$!z\$yO2S1zQ18g00TQS1{!sG'!w'$|Q1x!tl$=Q1ZQ17!s5$8O2O1!sq+g00UnS1}Q1xO1O2!w\+f0Q1jO2!xX%Q!vs$f0Q1oO2g00VKS1~!uA$wQ1`!uY-_O3Q1aO2S20O2!s0$f1!w,$21O3Q21!vl01S22O3O3Q1SO4!u[,22Q1xO4!sQ1!tc&2!tc$Q!z]$Vh!tk'N!y/'!y$'2S23g00WFS24f0Q1S!w2$25f1O3i211xi223st2i238reservedn2001121000120122123f0O4S26i243st1i251p!sM01124125!y+-Ag00WfS27!y$$>!y$%28!#:+$XCQ28O1S29Q!~<%g00XcS2:Q28!sj$>!vc$!zd&O4S2;Q!sC3\Q1p!uh$Q!u^%<g00YCS2=!s[%!|C'gO1S2>O1S2?O2S2@O4S2A!ss4kQ1mO4S2B!t570Q1>f0!zr$e!wS-000S2C!yw$!#3V&Yc!uN&D!|c%O3Q2D!|G227Q28!t562C!yk$S2EQ!yi&!yc'2CO3S2FQ!ya+S2GO4!si7E!v/,Q2=Q2GQ2?O2!sR9C!yX$S2H!#4r%4Q!u+'!tq&10Q!wf$!|=$!}x%vQ2F!}H+2I!#:,$2JO1!vU7uQ1}Q2I!|[&!t-&!v-;!t;&MQ1SQ2IO2S2K!sz4|Q2I!uB81|!xw/L!uq$I!uq=!sU&!#5i'2MO2S2N!s]&!sA%2>!sA%O!sjA!#7&'2PO2S2Q!sj0!#7Q+Q!#7E,2R!sy8z!vB,S2S!yU>!s^12HQ1`Q23Q24!zg$FQ2K!vb%!zh01!~Y&!xT-O3O3!#@?%Q2CO4O3!#BY$S2Tg00ZCS2U!#Az&!#=7$0Q2JQ13!sN,Vf3Q13f6O6S2W!#>:&!yB-!#5d+dO3S2X!yP,Y!yP&Z!#>x$2[Q!t;6K!t;0\f1Q13f7O6S2]!t;'!yE%YO2S2^!sq&_Q!#??5!#:J:tQ2^!sD'!#9K$zQ18Q1{!z'$Y!#9$'!#?g$[!{=-Y!z&%`!#8u&k!#8n,p!}w&2X!}i/a!#<['S2bO3S2cQ2b!#8U2d!#8U6dQ2Y!#8U7kQ!#7p$S2e!#7422123Q1d!sn,>Q1A!#4&&D!#439pQ2a!zY52<!{<$a!|_$S2f!z{6k!#3J3S2g!#3M1!vb$!t%3`!{\/h!~{A2^!~p7Y!u#6!~`%Y!u#&i!sH6N!sH'OO2S2j!sH6Q!sH'RO2S2kO4Q!}L,S2l!}OD1k!}O4^!zl%!}OAS2m!}R11d!}R/n!{EPf0!{DGQ13O1Q!zN8o!ta%p!zQ3o!zQ7!zD[!y@3!t^&!x}5S2q!sQ/f0Q!wOWf0!wNIr!wN?sQ16!wB1[!t81S!#BK't!wA-[!yo$k!s/$NQ2j!s/$LQ2i!sJ$!w\%!#3T-[!}4$f!s;$pQ!#3J,O3S2u!zN'O3O!w,%O2!y%4!#3,$tQ2pO!wQN!w/+2l!vn62t!vE-v!vE7eQ2^f0O6Q2Zf1O6!#OG:!x[+1rQ!#K$326!#E9B!yN9!t}$!#D_'!#Cs'!#Cb8d!#CF+Q!#C<E!zi42Z!zi9Q!}}9S2wei262H3pB2126i272H2!s2$7Q19f6!vJB9O1S2x!vMg2x!v,5p,1c!#E[%y!#HI&!vS62y!#E=-@!sJ7!sp%jO2Q1m!sF92p0!wAQ!si:!t|$zp,1q!tz9z!#G9/p,1q!#DG;!sx&jO2S2{!#G<Ep,3res!#PV&!uz7eQ1}!sL%!#G+>0!#G+6!s]&2S2|!t%;hO2S2!t-'!us8}!us2!t~$!#J1<}Q2M!sP0O!sP>P!sP0R!vq;1eQ1y!xU5!#FYF{!#<03|!v7+!v]2!#F\>!#_u+2~eQ1BepB0126!#CZ$W!#<>+2TQ2WQ!#Eb;!#8K+30!#Eb+3!#^D&2^!#^3$32!sx-!#=D'4Q!#9$C2Y!#9$&33Q2u!#7xA33Q2o!#7xXD!wm4kQ33!#7x+34O!#7xE2we!#4q$!#4k0!w%4n20!wq+11000!s'$i281o!s`$8!sQ$7!wT%KQ1UQ!#ah5!wk1!#K^7!we-5!#K^+36!sI'Z!we&7Q2]Q!#JD+4Q!#B1y4!#B1938!w'%9!#B1138!#B1~!t^&!#B153:Q!#@x?3;!zv9!#@eU!#MD$2uO3S3<!}],!#@JD39!{PO3:Q!#?{H!{%K!#3+236Q37Q31Q!~J,!y]/4Q!vR;33Q3<!~7E38!ueR!}h~!}h+!}c3!sL?i292H1!sR$9!v_%;Q1IQ!#nG5!~NB4!~N0!#Vo$4!~7%=!#Vo?eO3S3>!#Vo'3?!#Vo$3@!#U|$3A!s|-\f1Q14!#7t$B!#VX/3?O2S3C!sZ&D!#VXP3C!#3/;3?!#3/'!#VX33?O1O2S3E!#m,,e!#?{$3F!#hS-!s=$oO2S3G!#Vn%3>!#Vn,3HQ1q!#3q$IO3S3JQ3I!#492KO!#Vl43KQ3?!#Vl63F!#Vl&3L!#4C8e!zp9:Q!#H^Ji!#>d2S3M!sl0!sQ+3GQ3H!#@%73G!#aB,3NQ2=Q3H!#U`$3O!sX5!vr'!tE-S3P!#6<1!#Wa6!wg$!s\&S3Q!#Wa@3C!tx4|!w,$!#A&3L!u#$?!u#&RO!#Wa93?!#Wa$3SO!#Wa93?!#Wa$3TO!#Wa/3U!#BWC3F!#BW23C!{u%!#S9A3V!#461e!#9?-W!#<Vj!|M-!#OY$!{C8X!ta%Y!{F3X!{F7!{9Q!zT+!y@4!t^&!x}5S3Z!sQ/f0Q!wOW!#Wa$!wNE[!wN?\!#:;53F!#=g53T!#=g%3S!#=g%3R!#=g%3?!s\%!#WN+3NQ3O!s/$GQ3H!sM$!#zx'kQ1mQ!#Wr%@!s8$!#yv4!z_,]!s5/!u2%!#;r6!u%%3YO!wmN!wK+3U!w26!#W}-3^!va7eQ3Cf0O6Q3@!#W}C4!#W}l4O1!uC$!#3i8!zC53@!zC9Q!}W9S3_!#A?S4Q2TQ3=Q!#<8-!#M-$!#<8%`!#<8%3C!#HG%a!~],!~i,4Q!zM;!{_+3?!#M-'bQ3]!y%B3bQ3X!y%X!#M-4!su$!y%-c!y%G!vjK!#BDH!#M%D!#AY0!#Lj$!#AY%d!wI'@!wI&eQ3BQ!#@V+4Q!#7:y4!#7::f!vg%g!#7:2f!#7:~!t^&!#7:6hQ!#6%@i!#6%lEQ18!z}$S3j!#57Og!{4PhQ!#4hH!~Q\dQ3eQ3`Q!~-,4!~-1!vR:3bQ3j!}sFf!ueS!}L~!}L;!sLD9!#M8D:2B1!s2$:o").
Qed.

Lemma p0_eq : p0 = aadd c (UNIT * off).
Proof. unfold p0. destruct (Z.eqb_spec off 0) as [->|]; [| reflexivity]. unfold c, aadd. cbn. f_equal. lia. Qed.
End EF.

Fixpoint lastw (l : list (aptr * Z)) (r : aptr) (acc : option Z) : option Z :=
  match l with
  | [] => acc
  | (a, v) :: l' => lastw l' r (if aptr_eqb a r then Some v else acc)
  end.

Lemma lastw_acc l r v : lastw l r (Some v) = match lastw l r None with Some w => Some w | None => Some v end.
Proof.
  revert v. induction l as [|[a w] l IH]; intros v; cbn; [reflexivity|].
  destruct (aptr_eqb a r); [| apply IH]. rewrite !(IH w). destruct (lastw l r None); reflexivity.
Qed.

Lemma wrs_lastw l : forall st r, TKS st (s_tick st) ->
  cell_read (get_shadow (wrs l st) (fst r)) (snd r) =
  match lastw l r None with Some w => Known (Z.land w 255) | None => cell_read (get_shadow st (fst r)) (snd r) end.
Proof.
  induction l as [|[a v] l IH]; intros st r TK; cbn [wrs lastw]; [reflexivity|].
  rewrite IH by (apply TKS_wr8; [cbn; lia| exact TK]).
  destruct (aptr_eqb_spec a r) as [<-|NE].
  - rewrite lastw_acc. destruct (lastw l a None); [reflexivity|]. apply cell_read_wr8_same. apply sh_ticks_of. exact TK.
  - destruct (lastw l r None); [reflexivity|]. apply cell_read_wr8_other. congruence.
Qed.

Lemma known_range X st L BL LS q v : INVL X st L BL LS -> cell_read (get_shadow st (fst q)) (snd q) = Known v -> 0 <= v < 256.
Proof.
  intros INV H. eapply known_byte; [| exact H]. intros sh o' v' t Hs Hc. exact (proj1 (proj1 (TKS_of _ _ _ _ _ INV _ _ Hs) o' v' t Hc)).
Qed.

Lemma land255_range a : 0 <= Z.land a 255 < 256.
Proof.
  split; [apply Z.land_nonneg; right; lia|].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.
