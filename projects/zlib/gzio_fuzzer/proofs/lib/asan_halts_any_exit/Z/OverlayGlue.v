(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/OverlayGlue.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeO2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeO6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import OverlayIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import OverlayBlock.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import OverlayTF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import OverlayScan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import OverlayFacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_OverlayGlue () := KReplay.lz_vm "#$-`I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeE59sym_codes!s|a>DeflateOverlay!s}$lcode!s}a<!s}&State7L_CODES!uvbCompressModel6!tw%!w5<3mul!wp@2!sD=8positive01!sKG3!sKG2!uso8sym_dist!{%82eq!{C49Datatypes4bool00!yLp:sym_isdistK!tFA2!sFB1!{4ud!{4sD!{4g<!tq&Block6scost!sxb;!sx&Glue7osym_of!vlp5!tt$K!z1;1I!v/m4osym00K!sxs2!sxt1!xun:sl_of_!zn$!#5-;add!tAn;x!tA$!#8@f!s}1d_of!}1g6ZIface7arr_get!}~n?static_ltree_dl!|:p6sym_xl!t}vd!t}}dC!~:78eq_ind_r!uCn=extra_dbits_a!t#ul!t#ulength!}S$_a!}U=eqb!tDn8LITERALSC!#;};negb!w~86!w~%!#>a75False!#G%94True00K!sB=1!t?89!s{$_ind!zZp4nsym!#>u<list01I4!wW&9micromega:ZM!s1';!wl%!tX$!#AQ>!sr$0K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eK!xh5!u^-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vV8!sI22!sIE!tbE3Op2!#I,-!uq81!vX<8B!uJ&C!yg@CZ!sT$Checker_sound!sXA=!sX0C!y=<4f!|Nd!#D7-8xl_table!z9F8!sJF5!wGI3!sMI5!wn<6option!#MMb!v%0s!v%&!syod!v|L3!sJF:!sJF1!}mB!vPoxd!vPg!#DH&Huff14lsum!#E@m5zruns!#<~;6to_nat!t?n7ob_lenL!zy<3nat!#RF=!sE$!#[m<3sub!~|+5Lists4List2InC;!xGk5!u@$9WithTrees;lmax_ge_256!#=q73no!#]Tn36tp_LDu!#B~nds_d_max_!#K:d!#RV2ov_X6!tzrl!tz+!#?7?1!tEn?ds_dyn!#L_%fc!t%n3LenK!sum7!tp$id!#[Uq7op_his!~lc!{0-Z4z!#4}d!sv1!#>=c!vh09END_BLOCK!y_vd!y_'!#BL;and!#L}oB!#gpg!}C4bl_!{zi!x9/;zsum_nonneg!#:><of_nat!#6s75proj1!t`n8zind_le1!#?ME7!u%<8eqb_refl!#:-|7LX_lenL!#GM5;ZifyClasses;rew_iff_revI!#<^?0!w#23Nat3add!#mU=ax!tLB5mkrel!x$87iff_sym!t,34Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8PeanoNa!u><!t73add!uDEapp!sn>8inj_succ!so68ZifyInst@!{5%_!#BT$_eq!y\=max_spec!#o%8or!#W#3!#TV2!#P=6!#UJ:2!#KVC5Psatz06!sOK!sxL4!#R4=3Pol!#sj>1Z!#JU7!u\;!~6G6!t]>!#Sk%4!#[@73an!#<~c!~R'Scan9zruns_pos!zXB7!~D&!sMB9and_morph!|aCeq!su%!u[68!#3T$flC:!#52q!ud%nil!v`m;!sz%split!t~zext!vlB3inj!~p?7Inj_Z_Z!#:ea!#OY/lmaxc!#9t|8!t-$_eq!u&oruns1!sws2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma forallb_zrange : forall (f : Z -> bool) lo n, forallb f (zrange lo n) = true ->
  forall i, lo <= i < lo + Z.of_nat n -> f i = true.
Proof.
  intros f lo n H i Hi. rewrite forallb_forall in H. apply H. unfold zrange.
  apply in_map_iff. exists (Z.to_nat (i - lo)). split; [lia|]. apply in_seq. lia.
Qed.

Lemma xl_table : forall lc, 0 <= lc < 256 -> xl_of_lcode (arr_get length_code_a lc + LITERALS + 1) = arr_get extra_lbits_a (arr_get length_code_a lc).
Proof.
  pose proof (forallb_zrange (fun lc => xl_of_lcode (arr_get length_code_a lc + LITERALS + 1) =? arr_get extra_lbits_a (arr_get length_code_a lc)) 0 256
                ltac:(vm_compute; reflexivity)) as H.
  intros lc Hlc. apply Z.eqb_eq. apply H. cbn [Z.of_nat Pos.of_succ_nat]. lia.
Qed.

Lemma xd_table : forall d, 0 <= d < 30 -> xd_of_dcode d = arr_get extra_dbits_a d.
Proof.
  pose proof (forallb_zrange (fun d => xd_of_dcode d =? arr_get extra_dbits_a d) 0 30 ltac:(vm_compute; reflexivity)) as H.
  intros d Hd. apply Z.eqb_eq. apply H. cbn. lia.
Qed.

Lemma sl_table : forall c, 0 <= c < 286 -> sl_of_code c = arr_get static_ltree_dl c.
Proof.
  pose proof (forallb_zrange (fun c => sl_of_code c =? arr_get static_ltree_dl c) 0 286 ltac:(vm_compute; reflexivity)) as H.
  intros c Hc. apply Z.eqb_eq. apply H. cbn. lia.
Qed.

Lemma sd_table : forall d, 0 <= d < 30 -> arr_get static_dtree_dl d = 5.
Proof.
  pose proof (forallb_zrange (fun d => arr_get static_dtree_dl d =? 5) 0 30 ltac:(vm_compute; reflexivity)) as H.
  intros d Hd. apply Z.eqb_eq. apply H. cbn. lia.
Qed.

Lemma xb_table : forall b, 0 <= b < 19 -> xb_of_bl b = arr_get extra_blbits_a b.
Proof.
  pose proof (forallb_zrange (fun b => xb_of_bl b =? arr_get extra_blbits_a b) 0 19 ltac:(vm_compute; reflexivity)) as H.
  intros b Hb. apply Z.eqb_eq. apply H. cbn. lia.
Qed.

Lemma lsum_zrange : forall f lo n, lsum f (zrange lo n) = zsum f lo n.
Proof.
  intros f lo n. unfold zrange. revert lo. induction n as [|n IH]; intros lo; [reflexivity|].
  cbn [seq map lsum]. rewrite zsum_shift, Z.add_0_r. f_equal.
  rewrite <- seq_shift, map_map. rewrite <- (IH (lo + 1)). f_equal. apply map_ext. intros; lia.
Qed.

Lemma countZ_zrange : forall P lo n, countZ P (zrange lo n) = zsum (fun i => zind (P i)) lo n.
Proof. intros. unfold countZ. rewrite lsum_zrange. apply zsum_ext. intros. unfold zind. reflexivity. Qed.

Lemma lmax_filter_zrange : forall (P : Z -> bool) lo n m,
  0 <= lo -> lo <= m < lo + Z.of_nat n -> P m = true -> (forall i, lo <= i < lo + Z.of_nat n -> P i = true -> i <= m) ->
  lmax (fun c => c) (filter P (zrange lo n)) = m.
Proof.
  intros P lo n m Hlo Hm Pm Hmax.
  assert (IN : In m (filter P (zrange lo n))).
  { apply filter_In. split; [| exact Pm]. unfold zrange. apply in_map_iff. exists (Z.to_nat (m - lo)). split; [lia|]. apply in_seq. lia. }
  pose proof (lmax_ge (fun c => c) _ m IN) as A. cbv beta in A.
  destruct (lmax_in (fun c => c) (filter P (zrange lo n)) ltac:(intros E; rewrite E in IN; exact IN)
              ltac:(intros x Hx; apply filter_In in Hx; destruct Hx as [Hx _]; unfold zrange in Hx; apply in_map_iff in Hx; destruct Hx as (k & <- & _); lia)) as (x & Hx & Ex).
  cbv beta in Ex. apply filter_In in Hx. destruct Hx as [Hx Px]. unfold zrange in Hx. apply in_map_iff in Hx. destruct Hx as (k & Ek & Hk). apply in_seq in Hk.
  pose proof (Hmax x ltac:(lia) Px). lia.
Qed.

Definition osym_of (s : deflate_state) (j : Z) : osym :=
  if sym_isdist s j then OPair (sym_lcode s j) (sym_dcode s j) else OLit (sym_lcode s j).

Definition osyms (s : deflate_state) : list osym := map (fun k => osym_of s (Z.of_nat k)) (seq 0 (Z.to_nat (nsym s))).

Lemma ssum_map : forall (f : osym -> Z) (g : nat -> osym) st n,
  ssum f (map g (seq st n)) = zsum (fun j => f (g (Z.to_nat j))) (Z.of_nat st) n.
Proof.
  intros f g st n. revert st. induction n as [|n IH]; intros st; [reflexivity|].
  cbn [seq map ssum]. rewrite zsum_shift, IH, Nat2Z.id. f_equal. f_equal. lia.
Qed.

Lemma ssum_osyms : forall s f, 0 <= nsym s -> ssum f (osyms s) = zsum (fun j => f (osym_of s j)) 0 (Z.to_nat (nsym s)).
Proof.
  intros s f Hn. unfold osyms. rewrite ssum_map. apply zsum_ext. intros j Hj. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma length_osyms : forall s, 0 <= nsym s -> Z.of_nat (length (osyms s)) = nsym s.
Proof. intros. unfold osyms. rewrite length_map, length_seq. lia. Qed.

Section Block.
Variable s : deflate_state.
Hypothesis OP : overlay_pre s.
Let N := nsym s.
Let RN : 0 <= N <= ds_lit_bufsize s - 1 := op_nsym _ OP.

Lemma fL_osyms : forall b, ob_syms b = osyms s -> forall c, 0 <= c < 286 -> fL b c = arr_get (ds_dyn_ltree_fc s) c.
Proof.
  intros b Hb c Hc. destruct (op_hist _ OP) as (HL & _ & _). rewrite (HL c) by (unfold L_CODES; lia).
  unfold fL, scount. rewrite Hb, ssum_osyms by lia. unfold END_BLOCK. f_equal.
  apply zsum_ext. intros j Hj. unfold osym_of. destruct (sym_isdist s j); reflexivity.
Qed.

Lemma gD_osyms : forall b, ob_syms b = osyms s -> forall d, 0 <= d < 30 -> gD b d = arr_get (ds_dyn_dtree_fc s) d.
Proof.
  intros b Hb d Hd. destruct (op_hist _ OP) as (_ & HD & _). rewrite (HD d) by (unfold D_CODES; lia).
  unfold gD, scount. rewrite Hb, ssum_osyms by lia.
  apply zsum_ext. intros j Hj. unfold osym_of. destruct (sym_isdist s j); reflexivity.
Qed.

Lemma NSYM_osyms : forall b, ob_syms b = osyms s -> NSYM b = N.
Proof. intros b Hb. unfold NSYM. rewrite Hb. apply length_osyms. lia. Qed.

Lemma dcostS_osym : forall b j, 0 <= j < N ->
  dcostS b (osym_of s j) = (if sym_isdist s j then ob_lenL b (sym_lcode s j) + sym_xl s j + ob_lenD b (sym_dcode s j) + sym_xd s j else ob_lenL b (sym_lcode s j)).
Proof.
  intros b j Hj. pose proof (sym_codes s OP j Hj) as (A & B & C & Lit & M).
  unfold osym_of, dcostS. destruct (sym_isdist s j) eqn:ISD; [|reflexivity].
  destruct (M eq_refl) as (M1 & M2 & M3). unfold sym_xl, sym_xd. rewrite xd_table by (unfold D_CODES in M2; lia).
  unfold sym_lcode in *. unfold sym_isdist in ISD. destruct (sym_dist s (3 * j) =? 0); [discriminate|].
  rewrite xl_table by lia. reflexivity.
Qed.

Lemma scostS_osym : forall j, 0 <= j < N -> scostS (osym_of s j) = scost s j.
Proof.
  ltac2:(KReplay.run1z (kr_t_OverlayGlue ()) [] "#$39p%1p%2p%3p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0p,1NO2O2g002?p,1sp,2OPf1f0O4Q11!s%$2Q13g003US16p,1sf1O2S17O2Q15Q17g004lS18O2O2!sY26?S19p,1sg007RS1:g007oS1;g008MS1<g0092S1=O1O1S1>!t$%?O2S1@!t,&@Q!sT$9WS1AQ!s%9!sd$O1S1B!s/%!s3%CO1S1D!tc6:<S1Ep,1sQ!t8%FO2!sB$FQ1;!t0:C!t#,!t,'G!t$&g00;QS1Hg00;kS1Ig00<KS1J!vG,Kg00=cS1LO3!uH$!vb%2O2S1MQ1DO2pB1000Q1HQ1IQ!sU$>CS1NO3!u+$5Q1DQ1M!u=4>cS1O!sq,P!vN&Pg00@:S1Q!tn%2!uK$=O1Q!uj':Q1>!sY%RO2S1SO2O2!tR'!s2%!t91!tJ&5Q1MQ!xS5Q!xN%Q!ss%T!sP&TQ!w@5Q1S!t_&SQ!v\+!uk'J!u?,UQ!vH23O2S1V!vH6UQ!vC2V!t@3O!sg,W!ti&WQ!v9B3!u{'!v31!tC$0g00AMS1Xg00B_S1Y!t-'O1g00D1S1Z!s8+3f0!tX-!uA%4O2S1[!tX&[!vm?!tY$5O2S1\O2S1]!sZ&]!vw8!u5&!sP$^!uQ&^!w';!s{$_!w'36O2S1`!w'6_!w'3`!w'9!sg$a!tu&a!w'C!sT$bO2S1c!w17!v/6!sS$d!t-&d!u}8c!t?&c!uq;!tD$e!uq37O2S1f!uq6e!uq3f!uq9!sg$g!ti&g!uqC7O!yv6!yt%Q1XQ!yj&7O2O1Q!ye&7!ye4!y</!y[$S1h!tO&h!y9?!sW$9!sW%i!ts&i!vM;9O2S1j!vM3:O2S1k!vM6j!vM3k!vM9!sg$l!t|&l!vMC:!t{%m!vP5!t$/m!sh&m!uB;!tC$n!uB3;O2S1o!uB6n!uB3o!uB9!sg$p!uB&p!uBC;!xi5!xg4;!xg/;!xg4!su/<!v9%q!t@&q!ur;=O2S1r!ur3>O2S1s!ur6r!ur3s!ur9!sg$t!ur&t!urC>!ur7!tw2!sx$u!tw3?O2S1v!tw6u!tw3v!tw9!sg$w!tw&w!twC?!tw3!wi4?!wi/?!wi'!u?/@O2!u<3AO2!u96J!sB,!uA1!s[%BO2!uI9BO2S1x!uI&x!uICB!uI5J!sm'Q1Ig00EDS1yQ1If!zQ'!tj+CO2f0O3!s8$!s>/E!s>'HQ1If1!ue3GO2S1z!uh4f!u_:HO2S1{O2S1|!ue7!sE$}!ue&}!ueCH!uc'S1~!x31g00E^S20!x>$IQ20f3g00G0Q1{Q1}O2g00HBQ1{O1n010!s#$20000g00ITS21f0O1g00JjS22Q!s%&1f1!s;$KGS23f1O1O!te%<!#Er/24!t+$L^S25f0O1O2i201si211ci222lci232dcn011!tA$2101212012212!wE%0f3!tC'2g00N5S26!uK%OBS27Q1{O3S28g00P]S29!vX'O2Q!sN'R1S2:Q1}O3!t\$SLS2;!sM/8!um1O3i241MpB1124i253Lit!s3$5i263ISD!s3$6f!}}2DO2S2<!xW&!s?%N!y6$S2=!y9-F!{x&S2>!{{1N!sa$S2?!y=-z!{n9GO2S2!#JI%2@!y/CG!{n,S2A!tC%f0Q!{`$Q1NO2S2BO1Q2A!t6$|Q1~!~Z&!x\-!u4'IO2S2CO1Q23Q2C!xd$24O2Q25!tj'!sH$D!s@%!s%+6!su$7Q2CO3Q!wj&I!wj,Q2:Q2DO3O2Q!w`&!sC$!#3h$!|?/JO!~x:KO2S2E!v0&E!v0CK!v-'!sq7LO2S2F!sq&F!sqCL!so'!vP;MO2S2G!vP&G!vP7!sH$H!vP;G!vP,M!vP2H!vP/M!vP,!uG2!xP$I!uG&I!uGCO!uG%g00T`S2J!t:$!|V&U>S2K!s|'PO2S2!{D$MQ10!uv=QO2S2N!uv&NO1S2O!uy&S2Pf0!uk9NO3!tD+VWS2Q!s4+X0S2R!#D80!uF$S2SO3S2TO3O2S2U!vD,!t}&!tU$V!vO%!sA%KQ2VO3S2WO2O3i271zpB0127Q!uk&4!uM1PQ2W!t{,U!u0%!sb$!s]1!u:'!uu&!vE$XO3S2Y!vE5f0Q!v++!t,1!s9,!t-'g00YI!wq1!t&$ZO2Q13O2!~'$I!xk-IQ1!~E$!vI/RO2S2[O2S2\!w:1RQ2\O3g00YfS2]O!y2+O2!#5r0S2^!y_&^!sI$AQ1<!s%-B!#V+/2_!|%+Ig00[:S2`f1O1!#5z$!#5l%!#80%!tu0UO2S2aO2S2b!tu4bO3Q!tp1S2c!ts1!#<n-!#6M/!t:$4!t:1VO2S2dO2S2e!t:4eO3S2f!t=4g!#8~12S2h!#3P6!t%$i!vN&i!}/=2dO!#@602h!|^4!ym+!u:$5!u:1W!{h%j!u74jO3S2k!u74l!xC3mO3S2n!}Y$m!#4Q,!|7'!uF&!zL$S2o!}j0n!sM'QQ2kO3S2p!se+o!|h%82M1pB1128!#<A$!#<:$!#<3$i291A!s1$9!#4h-2S!vT&SQ!y[/Q2`Q1N!yW2!v#/T!v#%q!xp;2bO2S2r!ws7!z2$s!tE&s!ws>a!wq%S2t!t1,rg00[X!tp0IQ1Ip-0f0g00\4S2ug00\Qi2:1bn0112:!wD'i2;1e!~B$;g00\mQ1Nf3O6Q!sX$]I!xx<!xK%v!w{$j!w{-!we1vQ!wW3f0O2i2<1HpB212<!tH$8!s+$4!s+$5!s+$6!s+$9!wY-!sv%T!yc4!#K%%2w!wq5L!wq1!z\3q!~%4!w~<cO2S2xQ!w:/x!#6p0QQ2fO3!#6b4!vO-lO3S2y!#7`$!vI6y!vI4!#8$%1y!#9r$]hS2zp,1s!ty%HQ10p,1NQ!s;+3S2{eS2|Q2{!tW$0!s^%_:S2}g00_ZS2~O1g00`FS30Q!s3'f!sM%aDS31Q10f2O2f1Q!s2%3O2O4g00abS32Q1!#HX$b@S33g00bdS34!s;'cOS35g00cnS36Q36g00dNS37g00dnS38!t3%eYS39Q10Q!s+-g00f<S3:!u#$=O2S3;Q!s4&!#IB%2O3g00f_S3<!vk$4O2O3!sJ'<!sJ+S3=g00gBQ3=!u'$giS3>O7g00hIQ!tx&Q37O2S3?g00hkf0f2Q2B!#8q'i]f!uu$!yL$dg00jI!t1$3f1O3O4S3@i2=4__ff!z{$=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!x8$@i2A4__x2!s4$Ai2B4__x!xT%B!ww+!#=:3f!|j'f2O2S3AQ3AO3pB112@!s+$!#4n$Bf0!#6/3X!vE$!z_,!{`'!#4b/XO!s}$BO3S3C!sU,7!tP&3C!|22O3O3i2C7__arith!u^$Ci2D5heq_N!s5$D!~s$g!y,$jhQ2eQ!zR+2}!z5$Q!z=&!y|&1O2S3DQ!yx,l;S3E!wy,5Q!yi$Q!yd$l_S3F!sB7Q33!s=98!z%$!yQ$1!#NB$mCQ3;O4Q3>O7S3G!s`B;g00mjS3H!sk'DO2!sc&O7S3Ig00nQS3JQ36O1Q3IO8Q3?Q3@!y;%!y/%!x~%!xv%!sj$1Q14Q15f0!#ap-2!z&%2S3KQ15f1!sB&!#3z$!xb%f0Q3BfOO2!w@%!w7%O2O6!#6H@!#8C%1020101fLf<f;f:f6O5!sh$:!#4e3Y!x3$XO1S3L!#4E'M!#4`/Y!yr=2Z!y@%!s`/O3eQ21!sz&Mg00o3S3NQ2X!y5>!y'+Q!x~9Q!xy;!xBDQ!x=+2_!x=0OQ!x8+O!x8CS3P!x;2!#9{&1Q!x1'!s8%!x1/S3Qf0!#Hp&RO2S3RfM!x?5!vs':Q2LO3S3Sg010FQ2L!vN%p-0!s%+!vZog011YS3T!sB7f3O6!vwM!#Hp2=!#Hk,3U!w;+S3VO7!w;,!tz:!~m:12=!s?4g012a!s<73EO5S3WQ3WO6!t?,!yX:!uw94O6!sX<!zI=!sr95O6O!t7<6O6O7O7O8!twDGQ3VO7O8!zkCi2E4__p!#:'$Ei2F4__p!#:'$Fi2G4__p!#:'$Gi2H4__p!#3M$H!z#311f1!{S%!x3$2!#Aa$f!$$H/!#:J$Xf5O2f6!#Jy,11Q3XQ15f2!sc&!{~+!|++!s+$E!s+$F!s+$G!s+$Hf0!#G56[!|}%!#Wt'!|]$YQ1Q!s<&DQ3R!#Go%3Q3YO2Q3Yf3f;O7!|}/S3Z!}$%5Q2LO1S3[g013eQ2LQ!s@&!#5u13MQ!#5m+3[!#5m2!#Y#$P!tj$3SO!#Xt'!s8$O3ei2I2M!w3%Ii2J2M!wM%Jf1f0O2n20!#M7$1012!#M@%!sF$!#GT%!sL=i2K1a!uI$K!#8W4!#G@&<!#g]%!#a-$L!s4%!#aE2L!#G`%!#`?%!#V]3zO3S3\Q!#@>&f0Q28!#F00Q3\O!#Z$$zO1Q3NQ1z!#87%3PQ3Qf0Q2CfD!#:f9!u/0!#:Z10f3f2O3!sX$6!#:\/!#mD+B!#mD-B!w:$!s~/!v`+1!vW&!w-2i2L1C!s1$L!sQEM1B!s1$M!sQC!s+$9!sL?2!sw$N2Hj!sR$Ni2O1!s1%Oo").
Qed.

Let TP : TPF s := tree_phase s OP.

Lemma prefix_from_core :
  (ov_hdr s - 3) + zsum (fun j => Z.max 0 (dcost (ov_LD s) (ov_DD s) s j - 24)) 0 (Z.to_nat N) <= 8 * ds_lit_bufsize s - 10 ->
  forall k, 0 <= k < N -> ov_wpos s k <= ov_rpos s k.
Proof.
  intros CORE k Hk. pose proof (op_biv _ OP) as Rbv.
  unfold ov_wpos, ov_rpos.
  assert (EXk : zsum (dcost (ov_LD s) (ov_DD s) s) 0 (Z.to_nat k) <= 24 * k + zsum (fun j => Z.max 0 (dcost (ov_LD s) (ov_DD s) s j - 24)) 0 (Z.to_nat N)).
  { pose proof (zsum_mono (dcost (ov_LD s) (ov_DD s) s) (fun j => 24 + Z.max 0 (dcost (ov_LD s) (ov_DD s) s j - 24)) 0 (Z.to_nat k) ltac:(intros; cbv beta; lia)) as M.
    rewrite zsum_add in M. change (zsum (fun _ : Z => 24) 0 (Z.to_nat k)) with (zsum (fun i : Z => 24) 0 (Z.to_nat k)) in M.
    assert (C24 : forall m lo, zsum (fun _ : Z => 24) lo m = 24 * Z.of_nat m) by (induction m; intros; [reflexivity | rewrite zsum_snoc, IHm; lia]).
    rewrite C24, Z2Nat.id in M by lia.
    replace (Z.to_nat N) with (Z.to_nat k + Z.to_nat (N - k))%nat by lia. rewrite zsum_split.
    pose proof (zsum_nonneg (fun j => Z.max 0 (dcost (ov_LD s) (ov_DD s) s j - 24)) (0 + Z.of_nat (Z.to_nat k)) (Z.to_nat (N - k)) ltac:(intros; cbv beta; lia)).
    lia. }
  lia.
Qed.

Lemma bbl_step : forall f X mb, build_bl_tree_loop (S f) X mb =
  (if 3 <=? mb then if negb (Len X TB (arr_get bl_order_a mb) =? 0) then mb else build_bl_tree_loop f X (mb - 1) else mb).
Proof. reflexivity. Qed.

Lemma mb_le_17 : Len (ov_X5 s) TB 15 = 0 -> ov_mb s <= 17.
Proof.
  intros H. rewrite ov_mb_eq. unfold tfb_mb. rewrite bbl_step.
  change (3 <=? 18) with true. change (arr_get bl_order_a 18) with 15. rewrite H. cbn [Z.eqb negb].
  pose proof (build_bl_tree_loop_range 16 (ov_X5 s) (18 - 1) ltac:(lia)). lia.
Qed.

Hypothesis HN : 1 <= N.
Hypothesis HB : tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) = 1.

Let lmax := ds_l_max_code (ov_X6 s).
Let dmax := ds_d_max_code (ov_X6 s).

Let LX : Z -> Z := fun i => Len (ov_X6 s) TL i.
Let DX : Z -> Z := fun i => Len (ov_X6 s) TD i.

Definition mkblock (FlD FlB : list Z) : oblock := {|
  ob_syms := osyms s;
  ob_lenL := fun c => arr_get (tree_dl (ov_X1 s) TL) c;
  ob_lenD := fun d => arr_get (tree_dl (ov_X2 s) TD) d;
  ob_forced := FlD;
  ob_BC := fun x => arr_get (ov_BC s) x;
  ob_BD := fun x => arr_get (tree_dl (ov_X5 s) TB) x;
  ob_bforced := FlB;
  ob_blcodes := ov_mb s + 1;
  ob_Hc1 := ov_hdr s - 3 |}.

Lemma zruns_ext : forall (L L' : Z -> Z) lo n, (forall i, lo <= i < lo + Z.of_nat n -> L i = L' i) -> zruns L lo n = zruns L' lo n.
Proof.
  intros L L' lo n H. unfold zruns.
  assert (G : forall m i cur acc, (forall j, i <= j < i + Z.of_nat m -> L j = L' j) -> zruns_go L i m cur acc = zruns_go L' i m cur acc).
  { induction m as [|m IH]; intros i cur acc Hm; cbn [zruns_go]; [reflexivity|].
    rewrite (Hm i) by lia. destruct (L' i =? 0); apply IH; intros; apply Hm; lia. }
  apply G. exact H.
Qed.

Lemma zruns_nil : forall L lo, zruns L lo 0 = [].
Proof. reflexivity. Qed.

Lemma Forall_osyms : Forall (fun x => match x with OLit c => 0 <= c < 256 | OPair lc dc => 257 <= lc <= 285 /\ 0 <= dc <= 29 end) (osyms s).
Proof.
  unfold osyms. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (k & <- & Hk). apply in_seq in Hk.
  pose proof (sym_codes s OP (Z.of_nat k) ltac:(lia)) as (A & B & C & Lit & M). unfold L_CODES, D_CODES in *.
  unfold osym_of. destruct (sym_isdist s (Z.of_nat k)).
  - destruct (M eq_refl) as (M1 & M2 & M3). lia.
  - pose proof (Lit eq_refl). lia.
Qed.

Section WithTrees.
Variable zL : ztree.
Variable zD : ztree.
Variable zB : ztree.
Variable FlL : list Z.
Variable FlD : list Z.
Variable FlB : list Z.
Hypothesis TFL : tree_facts zL 286 15 (fun c => arr_get (ds_dyn_ltree_fc s) c) FlL.
Hypothesis TFD : tree_facts zD 30 15 (fun d => arr_get (ds_dyn_dtree_fc s) d) FlD.
Hypothesis TFB : tree_facts zB 19 7 (fun x => arr_get (ov_BC s) x) FlB.
Hypothesis ZL1 : forall c, zt_len zL c = arr_get (tree_dl (ov_X1 s) TL) c.
Hypothesis ZL2 : forall d, zt_len zD d = arr_get (tree_dl (ov_X2 s) TD) d.
Hypothesis ZL5 : forall x, zt_len zB x = arr_get (tree_dl (ov_X5 s) TB) x.
Hypothesis LK1 : forall c, c <> lmax + 1 -> LX c = zt_len zL c.
Hypothesis LK2 : forall d, d <> dmax + 1 -> DX d = zt_len zD d.
Hypothesis LK5 : forall x, Len (ov_X6 s) TB x = zt_len zB x.
Hypothesis G1 : LX (lmax + 1) = 65535.
Hypothesis G2 : DX (dmax + 1) = 65535.
Hypothesis MXL : ffreq (fun c => arr_get (ds_dyn_ltree_fc s) c) FlL lmax <> 0 /\ forall c, 0 <= c < 286 -> ffreq (fun c => arr_get (ds_dyn_ltree_fc s) c) FlL c <> 0 -> c <= lmax.
Hypothesis MXD : ffreq (fun d => arr_get (ds_dyn_dtree_fc s) d) FlD dmax <> 0 /\ forall d, 0 <= d < 30 -> ffreq (fun d => arr_get (ds_dyn_dtree_fc s) d) FlD d <> 0 -> d <= dmax.
Hypothesis NOFL : FlL = [].

Let b := mkblock FlD FlB.
Let RL : 0 <= lmax < 286 := ltac:(pose proof (tp_lmax _ TP); unfold L_CODES in *; exact H).
Let RD : 0 <= dmax < 30 := ltac:(pose proof (tp_dmax _ TP); unfold D_CODES in *; exact H).

Lemma fL_freq : forall c, 0 <= c < 286 -> fL b c = arr_get (ds_dyn_ltree_fc s) c.
Proof. intros c Hc. apply fL_osyms; [reflexivity | exact Hc]. Qed.

Lemma gD_freq : forall d, 0 <= d < 30 -> gD b d = arr_get (ds_dyn_dtree_fc s) d.
Proof. intros d Hd. apply gD_osyms; [reflexivity | exact Hd]. Qed.

Lemma TFL' : tree_facts zL 286 15 (fL b) [].
Proof. rewrite <- NOFL. apply (tree_facts_ext zL 286 15 (fun c => arr_get (ds_dyn_ltree_fc s) c)); [intros c Hc; symmetry; apply fL_freq; exact Hc | exact TFL]. Qed.

Lemma TFD' : tree_facts zD 30 15 (gD b) FlD.
Proof. apply (tree_facts_ext zD 30 15 (fun d => arr_get (ds_dyn_dtree_fc s) d)); [intros d Hd; symmetry; apply gD_freq; exact Hd | exact TFD]. Qed.

Lemma lenL_used : forall c, 0 <= c < 286 -> ob_lenL b c <> 0 -> 0 < fL b c.
Proof.
  intros c Hc Hl. cbn [ob_lenL b mkblock] in Hl.
  destruct (Z.eq_dec (fL b c) 0) as [Z0|NZ]; [| pose proof (fL_freq c Hc); pose proof (op_fc _ OP TL c); rewrite tree_fc_TL in *; lia].
  exfalso. apply Hl. rewrite <- ZL1. apply (zo_len_unused _ (tf_ok _ _ _ _ _ TFL')); [rewrite (tf_E _ _ _ _ _ TFL'); exact Hc|].
  intros U. apply (proj1 (tf_used _ _ _ _ _ TFL' c Hc)) in U. unfold ffreq in U. cbn [existsb] in U. exact (U Z0).
Qed.

Lemma lenD_used : forall d, 0 <= d < 30 -> ob_lenD b d <> 0 -> (0 <? gD b d) || forcedD b d = true.
Proof.
  intros d Hd Hl. cbn [ob_lenD b mkblock] in Hl. unfold forcedD. cbn [ob_forced b mkblock].
  destruct ((0 <? gD b d) || existsb (Z.eqb d) FlD) eqn:X; [reflexivity|]. exfalso.
  apply Bool.orb_false_iff in X. destruct X as [X1 X2]. apply Z.ltb_ge in X1.
  apply Hl. rewrite <- ZL2. apply (zo_len_unused _ (tf_ok _ _ _ _ _ TFD')); [rewrite (tf_E _ _ _ _ _ TFD'); exact Hd|].
  intros U. apply (proj1 (tf_used _ _ _ _ _ TFD' d Hd)) in U. unfold ffreq in U. rewrite X2 in U.
  pose proof (gD_freq d Hd). pose proof (op_fc _ OP TD d). rewrite tree_fc_TD in *. lia.
Qed.

Lemma lmax_ge_256 : 256 <= lmax.
Proof.
  destruct MXL as [_ M]. apply (M 256 ltac:(lia)). rewrite NOFL. unfold ffreq. cbn [existsb].
  destruct (op_hist _ OP) as (FHL & _). rewrite (FHL 256) by (unfold L_CODES; lia). rewrite Z.eqb_refl. cbn [zind].
  pose proof (zsum_nonneg (fun j => zind (sym_lcode s j =? 256)) 0 (Z.to_nat (nsym s)) ltac:(intros; apply (proj1 (zind_le1 _)))). unfold END_BLOCK. lia.
Qed.

Lemma LX_ok : forall i, 0 <= i <= lmax -> 0 <= LX i <= 15.
Proof. intros i Hi. exact (tp_LD _ TP i Hi). Qed.
Lemma DX_ok : forall i, 0 <= i <= dmax -> 0 <= DX i <= 15.
Proof. intros i Hi. exact (tp_DD _ TP i Hi). Qed.
Lemma LX_guard : 15 < LX (lmax + 1). Proof. rewrite G1. lia. Qed.
Lemma DX_guard : 15 < DX (dmax + 1). Proof. rewrite G2. lia. Qed.

Lemma BC_split : forall x, 0 <= x < 19 -> ob_BC b x = TDcnt LX lmax x + TDcnt DX dmax x.
Proof. intros x Hx. cbn [ob_BC b mkblock]. exact (tp_BC _ TP x Hx). Qed.

Lemma gl_WB : zsum (ob_BC b) 0 19 <= 316.
Proof.
  rewrite (zsum_ext (ob_BC b) (fun x => TDcnt LX lmax x + TDcnt DX dmax x)) by (intros; apply BC_split; lia).
  rewrite zsum_add. pose proof (scan_total LX lmax ltac:(lia) LX_ok LX_guard). pose proof (scan_total DX dmax ltac:(lia) DX_ok DX_guard).
  change (zsum (fun i : Z => TDcnt LX lmax i) 0 19) with (zsum (TDcnt LX lmax) 0 19). change (zsum (fun i : Z => TDcnt DX dmax i) 0 19) with (zsum (TDcnt DX dmax) 0 19). lia.
Qed.

Lemma gl_blc : 3 <= ob_blcodes b <= 19 /\ (ob_BD b 15 = 0 -> ob_blcodes b <= 18).
Proof.
  cbn [ob_blcodes ob_BD b mkblock]. pose proof (tp_mb _ TP). split; [lia|].
  intros H15. pose proof (mb_le_17 ltac:(unfold Len; exact H15)). lia.
Qed.

Lemma gl_Hc1 : ob_Hc1 b = 14 + 3 * ob_blcodes b + zsum (fun x => ob_BC b x * (ob_BD b x + xb_of_bl x)) 0 19.
Proof.
  cbn [ob_Hc1 ob_blcodes ob_BC ob_BD b mkblock]. unfold ov_hdr.
  rewrite (zsum_ext (fun x => arr_get (ov_BC s) x * (arr_get (ov_BD s) x + arr_get extra_blbits_a x)) (fun x => arr_get (ov_BC s) x * (arr_get (tree_dl (ov_X5 s) TB) x + xb_of_bl x))); [lia|].
  intros x Hx. rewrite xb_table by lia. unfold ov_BD. rewrite <- (tree_dl_TB (ov_X6 s)), <- (Len_eq (ov_X6 s) TB x), (tp_len5 _ TP x). reflexivity.
Qed.

Lemma usedL_count : forall (P : Z -> Z -> bool),
  (forall i, 0 <= i <= lmax -> P i (LX i) = true -> 0 < fL b i /\ P i (ob_lenL b i) = true) ->
  zsum (fun i => zind (P i (LX i))) 0 (Z.to_nat (lmax + 1)) <= countZ (fun c => (0 <? fL b c) && P c (ob_lenL b c)) (zrange 0 286).
Proof.
  intros P HP. rewrite countZ_zrange.
  replace 286%nat with (Z.to_nat (lmax + 1) + Z.to_nat (286 - (lmax + 1)))%nat by lia. rewrite zsum_split.
  pose proof (zsum_nonneg (fun i => zind ((0 <? fL b i) && P i (ob_lenL b i))) (0 + Z.of_nat (Z.to_nat (lmax + 1))) (Z.to_nat (286 - (lmax + 1))) ltac:(intros; apply (proj1 (zind_le1 _)))).
  assert (zsum (fun i => zind (P i (LX i))) 0 (Z.to_nat (lmax + 1)) <= zsum (fun i => zind ((0 <? fL b i) && P i (ob_lenL b i))) 0 (Z.to_nat (lmax + 1))); [|lia].
  apply zsum_mono. intros i Hi. destruct (P i (LX i)) eqn:E; [| apply (proj1 (zind_le1 _))].
  destruct (HP i ltac:(lia) E) as [A B]. rewrite B. replace (0 <? fL b i) with true by (symmetry; apply Z.ltb_lt; exact A). cbn. lia.
Qed.

Lemma usedD_count : forall (P : Z -> Z -> bool),
  (forall i, 0 <= i <= dmax -> P i (DX i) = true -> ((0 <? gD b i) || forcedD b i = true) /\ P i (ob_lenD b i) = true) ->
  zsum (fun i => zind (P i (DX i))) 0 (Z.to_nat (dmax + 1)) <= countZ (fun d => ((0 <? gD b d) || forcedD b d) && P d (ob_lenD b d)) (zrange 0 30).
Proof.
  intros P HP. rewrite countZ_zrange.
  replace 30%nat with (Z.to_nat (dmax + 1) + Z.to_nat (30 - (dmax + 1)))%nat by lia. rewrite zsum_split.
  pose proof (zsum_nonneg (fun i => zind (((0 <? gD b i) || forcedD b i) && P i (ob_lenD b i))) (0 + Z.of_nat (Z.to_nat (dmax + 1))) (Z.to_nat (30 - (dmax + 1))) ltac:(intros; apply (proj1 (zind_le1 _)))).
  assert (zsum (fun i => zind (P i (DX i))) 0 (Z.to_nat (dmax + 1)) <= zsum (fun i => zind (((0 <? gD b i) || forcedD b i) && P i (ob_lenD b i))) 0 (Z.to_nat (dmax + 1))); [|lia].
  apply zsum_mono. intros i Hi. destruct (P i (DX i)) eqn:E; [| apply (proj1 (zind_le1 _))].
  destruct (HP i ltac:(lia) E) as [A B]. rewrite A, B. cbn. lia.
Qed.

Lemma LX_lenL : forall i, 0 <= i <= lmax -> LX i = ob_lenL b i.
Proof. intros i Hi. cbn [ob_lenL b mkblock]. rewrite <- ZL1. apply LK1. lia. Qed.
Lemma DX_lenD : forall i, 0 <= i <= dmax -> DX i = ob_lenD b i.
Proof. intros i Hi. cbn [ob_lenD b mkblock]. rewrite <- ZL2. apply LK2. lia. Qed.

Lemma gl_sc1 : forall j, 1 <= j <= 15 ->
  ob_BC b j <= countZ (fun c => (0 <? fL b c) && (ob_lenL b c =? j)) (zrange 0 286) + countZ (fun d => ((0 <? gD b d) || forcedD b d) && (ob_lenD b d =? j)) (zrange 0 30).
Proof.
  intros j Hj. rewrite BC_split by lia.
  destruct (scan_facts LX lmax ltac:(lia) LX_ok LX_guard) as (S1 & _). destruct (scan_facts DX dmax ltac:(lia) DX_ok DX_guard) as (T1 & _).
  pose proof (S1 j Hj) as A. pose proof (T1 j Hj) as B. cbv zeta in A, B.
  pose proof (usedL_count (fun _ v => v =? j)) as C. cbv beta in C.
  pose proof (usedD_count (fun _ v => v =? j)) as D. cbv beta in D.
  assert (HC : forall i, 0 <= i <= lmax -> (LX i =? j) = true -> 0 < fL b i /\ (ob_lenL b i =? j) = true).
  { intros i Hi E. rewrite <- LX_lenL by exact Hi. split; [| exact E]. apply lenL_used; [lia|]. rewrite <- LX_lenL by exact Hi. apply Z.eqb_eq in E. lia. }
  assert (HD : forall i, 0 <= i <= dmax -> (DX i =? j) = true -> ((0 <? gD b i) || forcedD b i = true) /\ (ob_lenD b i =? j) = true).
  { intros i Hi E. rewrite <- DX_lenD by exact Hi. split; [| exact E]. apply lenD_used; [lia|]. rewrite <- DX_lenD by exact Hi. apply Z.eqb_eq in E. lia. }
  specialize (C HC). specialize (D HD). lia.
Qed.

Lemma nz_le_UV :
  zsum (fun i => zind (negb (LX i =? 0))) 0 (Z.to_nat (lmax + 1)) + zsum (fun i => zind (negb (DX i =? 0))) 0 (Z.to_nat (dmax + 1)) <= vU b + vV b.
Proof.
  unfold vU, vV.
  pose proof (usedL_count (fun _ v => negb (v =? 0))) as C. cbv beta in C.
  assert (HC : forall i, 0 <= i <= lmax -> negb (LX i =? 0) = true -> 0 < fL b i /\ negb (ob_lenL b i =? 0) = true).
  { intros i Hi E. rewrite <- LX_lenL by exact Hi. split; [| exact E]. apply lenL_used; [lia|]. rewrite <- LX_lenL by exact Hi. apply Bool.negb_true_iff in E. apply Z.eqb_neq in E. exact E. }
  specialize (C HC).
  assert (C' : countZ (fun c => (0 <? fL b c) && negb (ob_lenL b c =? 0)) (zrange 0 286) <= countZ (fun c => 0 <? fL b c) (zrange 0 286)).
  { rewrite !countZ_zrange. apply zsum_mono. intros. destruct (0 <? fL b i), (negb _); cbn; lia. }

  assert (D : zsum (fun i => zind (negb (DX i =? 0))) 0 (Z.to_nat (dmax + 1)) <= countZ (fun d => 0 <? gD b d) (zrange 0 30) + Z.of_nat (length (ob_forced b))).
  { rewrite countZ_zrange.
    replace 30%nat with (Z.to_nat (dmax + 1) + Z.to_nat (30 - (dmax + 1)))%nat by lia. rewrite zsum_split.
    pose proof (zsum_nonneg (fun i => zind (0 <? gD b i)) (0 + Z.of_nat (Z.to_nat (dmax + 1))) (Z.to_nat (30 - (dmax + 1))) ltac:(intros; apply (proj1 (zind_le1 _)))).
    pose proof (zsum_existsb_le (ob_forced b) 0 (Z.to_nat (dmax + 1))) as F.
    assert (zsum (fun i => zind (negb (DX i =? 0))) 0 (Z.to_nat (dmax + 1)) <= zsum (fun i => zind (0 <? gD b i)) 0 (Z.to_nat (dmax + 1)) + zsum (fun u => zind (existsb (Z.eqb u) (ob_forced b))) 0 (Z.to_nat (dmax + 1))); [|lia].
    rewrite <- zsum_add. apply zsum_mono. intros i Hi. destruct (Z.eqb_spec (DX i) 0) as [E|NE]; cbn [negb]; [pose proof (zind_le1 (0 <? gD b i)); pose proof (zind_le1 (existsb (Z.eqb i) (ob_forced b))); cbn [zind]; lia|].
    pose proof (lenD_used i ltac:(lia) ltac:(rewrite <- DX_lenD by lia; exact NE)) as U. unfold forcedD in U.
    destruct (0 <? gD b i), (existsb (Z.eqb i) (ob_forced b)); cbn in U |- *; lia. }
  lia.
Qed.

Lemma gl_sc23 : zsum (ob_BC b) 1 15 + 3 * ob_BC b 16 <= vU b + vV b /\ 4 * ob_BC b 16 <= vU b + vV b.
Proof.
  destruct (scan_facts LX lmax ltac:(lia) LX_ok LX_guard) as (_ & S2 & S3 & _). destruct (scan_facts DX dmax ltac:(lia) DX_ok DX_guard) as (_ & T2 & T3 & _).
  cbv zeta in S2, S3, T2, T3. pose proof nz_le_UV.
  rewrite (zsum_ext (ob_BC b) (fun x => TDcnt LX lmax x + TDcnt DX dmax x) 1 15) by (intros; apply BC_split; lia). rewrite zsum_add.
  change (zsum (fun i : Z => TDcnt LX lmax i) 1 15) with (zsum (TDcnt LX lmax) 1 15). change (zsum (fun i : Z => TDcnt DX dmax i) 1 15) with (zsum (TDcnt DX dmax) 1 15).
  rewrite (BC_split 16) by lia. unfold REP_3_6 in *. lia.
Qed.

Lemma lmaxc_eq : lmaxc b = lmax.
Proof.
  unfold lmaxc. destruct MXL as [M1 M2]. rewrite NOFL in M1, M2. unfold ffreq in M1, M2. cbn [existsb] in M1, M2.
  apply (lmax_filter_zrange (fun c => 0 <? fL b c) 0 286 lmax); [lia | change (0 + Z.of_nat 286) with 286; lia | |].
  - apply Z.ltb_lt. rewrite fL_freq by lia. pose proof (op_fc _ OP TL lmax) as R. rewrite tree_fc_TL in R. lia.
  - intros i Hi Pi. change (0 + Z.of_nat 286) with 286 in Hi. apply Z.ltb_lt in Pi. rewrite fL_freq in Pi by lia. apply M2; lia.
Qed.

Lemma dmaxc_eq : dmaxc b = dmax.
Proof.
  unfold dmaxc. destruct MXD as [M1 M2].
  assert (FE : forall d, 0 <= d < 30 -> ((0 <? gD b d) || forcedD b d = true <-> ffreq (fun d => arr_get (ds_dyn_dtree_fc s) d) FlD d <> 0)).
  { intros d Hd. unfold forcedD, ffreq. cbn [ob_forced b mkblock]. rewrite gD_freq by exact Hd. pose proof (op_fc _ OP TD d) as R. rewrite tree_fc_TD in R.
    destruct (existsb (Z.eqb d) FlD); [rewrite Bool.orb_true_r; split; [lia | reflexivity]|]. rewrite Bool.orb_false_r, Z.ltb_lt. lia. }
  apply (lmax_filter_zrange (fun d => (0 <? gD b d) || forcedD b d) 0 30 dmax); [lia | change (0 + Z.of_nat 30) with 30; lia | |].
  - apply (proj2 (FE dmax ltac:(lia))). exact M1.
  - intros i Hi Pi. change (0 + Z.of_nat 30) with 30 in Hi. apply M2; [lia|]. apply (proj1 (FE i ltac:(lia))). exact Pi.
Qed.

Lemma runs_L : forall f, lsum f (zruns LX 0 (Z.to_nat (lmax + 1))) = lsum f (runs1 b) + lsum f (runs2 b)
  /\ (forall r, In r (runs1 b) -> 1 <= r <= 257) /\ (forall r, In r (runs2 b) -> 1 <= r <= 29).
Proof.
  ltac2:(KReplay.run1z (kr_t_OverlayGlue ()) [] "#$_Tp%1p%2p%3p%4p'2g0000S10Q10pB1000g00T`S11Q10p,4lmaxQ10g000NS12g00;QS13!s9$158S14f1g016HS15p,2LXg001ES16g017YS17g00JjS18!sr&g007oS19g0092S1:O1O2S1;O1S1<O3S1=O2Q18Q14f1Q15g0189S1>p,1bO1Q!s|$9LS1?Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Jg019kS1@O1O1S1AO1S1BO1S1CO1S1DO1!s$~!s$~!s$~!s$~!s$~!s$PS1EO1S1FO3S1GO2!#6B&Q!#6=+9g008MS1Hg009WS1IQ!s%6:!sr%JO1S1K!t&,L!s,%MQ17g01:JS1Nf0Q19!sZ$!sC&OO2O1O3O2O2O3Q12!#8t$:gS1PQ10f0Q1G!s>$g000iS1Q!se$:O1f1O2S1RQ1Qf1Q1MO2O2S1S!#:,$i201rpB1120S1TQ10Q!ss+!uQ/MQ17Q1Nf1Q1OO2S1U!tW$!tS%!t#'9Q1H!t}$H!s%$!u_&V!uX'W!tF%X!tF%!tA%O2O2i211zpB0121g01;>Q1QQ1O!#:n%O2g00[XS1YQ10p,2LXQ1OO1S1Z!us%<dS1[Q13!u%&6O3S1\O1!su%S1]!sA%Q1Z!sB&^g01==p,1sp,2TPQ1Og00EDS1_!sv%>Pg01?iS1`p,1s!u/%aO2!sm%p,4dmaxQ1aO3S1beS1cQ1bQ!sb'A<Q!s]/d!s]-!#=}$dO3S1eeS1fQ1e!s]'0]hS1g!s]&!sX+1NQ!s;+3S1heS1iQ1hg00_:S1jg00_ZS1kO1g00`FS1lQ!s3%1BUS1mQ10!s@$abS1n!s3'l_S1og00bdS1p!s;'cOS1qg00cnS1rQ1rg00dNS1sg00b@S1tQ!sQ&Q1qQ!sG$Q!sB$dnS1u!u5%f_S1v!w&$6O2S1wg00mCS1xQ!s<&!yE$yO4g00giS1zO7S1{Q!t$9Q!s{$Q1yg00mjS1|!sk'9!yn-!s%%K!}Q1}O2S1~O4Q1zO7O7g00hI!t0,sO2S20g00hkf0f2Q1_g00;kS21g00>CS22!w@%!s6$i]f0f2O2Q22O3dg00jI!uU%f1O3O4S23i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!|3$QQ16!v'%24g001cS25Q1OQ1}O2O2f0i257__arith!s\$5i265heq_N!s5$6i278heq_lmax!s8$7i28!s8$d!s8'8Q12Q24Q!t#$g004lS26O2O2eS27O4Q!|7'g00N5S28!zt%C3S29!z$%Q1OO3S2:!|:$O1!u-$!u1%!#3N$g01DN!{J+g01E]!sY&;O!sN$2;!~d'VO1S2<O1O2S2=!sC%1OQ1dO2S2>O2S2?!#G4&1G2!}E&OPO!t?%0!vP+f0O2S2@Q25f0Q!uC%!~0&!u5$Q!u0'f1O3Q18g01HGS2A!uP%IWS2Bg00YIS2Cg003US2Dp,1s!s|%Ef2O2O1i291jpB0129!wi$7!}/,1S2FO3Q2BQ2Cf1g01JgS2GO2O1O2O3!#6>&:1cpB112:S2H!u5,!u'&g00@:!u,3g01L<!u/-!u#$Q2Bg01MWg00<K!tt'Q!u/$>c!s6'!u%$2!#56%!t~$2FO3!tZ,;1d!tZ$;!tT31N5!tT6OI!v]/6!sn,<1b!sn$<O2S2I!w]%2HQ2Ig00\4S2Jf0!s6%f5Q11!t;$8!u=+Q2CQ2E!{S$!tx'S2K!t{'S2L!sJ&1OQ!vl'Q1]Q11Q21Q22Q21!zi+!s}$LQ2Bf0!sM%!zW$!sz$<g01PbQ!t#'!ug1Q18!#L<$R9S2MQ2F!wy$2O2g01RY!}D&!tx&!y%%!t+$!}U$NO1S2O!{7&O!{b'!sa$S4Q2NO1O3pB0!vF$=1i!t[$=O4!s{'LO2Q!#8f%!#85$iQ1h!tl$jQ1kO1Q!#7R'0aDS2PQ10f!|5$QQ!#7R,;S2R!#5x8!#67?wQ1xg00f<S2S!s7$:O2S2T!#5n%S2Ug00nQS2VQ1r!}x$TH!t4Tg00eYS2W!x[$T!#7H,!#P{$2XO3S2Yg00gBS2ZQ1w!#7<&6O8Q20Q23!#66$!#6&$!#5y$i2>4__x!xH%>!t$$@!xp+!#?B%!t,&[!xs$Q2J!#?-'!#?4&>f0Q2Lf4O!t%%5!#67$!#6'$!#5w&!yn1!s}+!yo&ei2?1H!sR$?!zB5Q22!sR/!yS$G!{%$g01TlQ2GO1O6Q2:f1!{B$7O2O6O1Q2?!y#5p-0!s%%!y09`fS2\!u}$!s+$!#=h%f1!s6&2Qf1!s;'O4O4!s4/!y\'Q!yW;o!s=P!z,?2XQ1xQ!z$&I!#D+&:!#=+%2S2]!xi&g011YS2^!sr7f3O6O7Q!sC:4!sC%!zn%Q!{zW2]Q!zD/!sr,!t?95O6S2_O8!zj=!zb%i2@4__p!zp%@i2A4__p2!s4$Ai2B4__p3!s4$B!xY1!#<A1!#:%$`f1!#8&$!#FH%1!#F+$2af5!{L5!s+$@!s+$A!s+$Bf0Q2JQ2>Q2=Q2;f4f;O6!{i;i2C1U!s1$Ci2D2_H!ts$Di2E3FHL!s3$Ef!te$n20110!s#$12!s/&i2F2f0!se$F!sk'G2Z0!s^$G!|A$^O1e!#JW%!#6O%bg01UNS2cQ1O!#5qGQ!#5b+!xaX1y!zV$!#5M+d!xd+!{M;{Q2dO7!xcC!t'$QQ1Of0!#;Z%!#8E$Of1O2O2!#4:0!#Im%!#4>>O2O6!#3n+2b!#BW'!v%%!tt$!#ND-6Q1<O3!sB,!#=f&14f3!ta%8!s2$Q!#QW&3!#O+7!#KW'!we$eO1S2fO3S2gO2S2h!#Pk'!#Ot/2gO3S2iQ!#N~0S2jO2S2kO2i2H1l!vD$H!xR5g01W0Q13g01W[S2lg01X:S2mQ1EQ1?Q2fO1S2nO2S2o!uX$S2p!#6z+1O!#C`$XQS2qQ16Q2eO2S2r!#8c-sO2S2tQ!sF%1;O2S2uO3g01XnS2vQ2l!sr$3Q2lO1Q2M!t'%O1Q2lQ!t\$YS!wJ'Mf1!sI$f0O1O3!sZ%!{v$3g01Z0!|%%O3i2I1y!ue$Ii2J1x!s1$JQ2oQ2tg01ZSS2w!t+%!tK'0!#BQ$[9Q2M!s%&!uM$[Y!u|$O!#Ov$!wZ$Q2nQ2sg01\<S2x!sj1?!sb'0Q18f!#<g,!tP%g01\aQ2fQ2rQ2x!uH$!sa+7!x8$!tx'!si$!vO$f0!sd'S2yg01]ES2zQ2eQ2!#Q[%!w8$O<S2{O<OBQ1<Q2u!t+D2yQ2zQ1;!s%$!uQ%;!sl%|O<g01^2S2}!wu,~g01^TS3!#CL$5!s?+31!w`'uQ1;O3O!#6?';Q16!#FP+u!|J%2O2S32!s5$0Q!t-%!yE$33Q!t%/!s:%4!sc'rQ2e!t%-2e!#R'$35!sG,!t+,6!s5$0!#7}'!#8$&!xO&^nS37Q1kg01_NS38g01`:S39!sD%`cS3:!sR$CO2S3;Q!s?'aLS3<!s1%b5!s-&V!{F'3=Q!s\&BO2S3>O3S3?!sa%!s?'AO2S3@!s4'@O2S3AO3S3BO3!zy$c4S3CO2Q!tj$Q38!sd1DO2!s7'<!s+$=Q3;O3!s:'>Q3AO3O3S3DO3Q!sn2DQ!t#8!uQ&Q3?!sc&!sM%!#89%O3!s$%!#8A+!#@}52!s<'PQ10f3O2S3Ef3!#A/Yg01c`S3F!#A4N2_!#?BATQ2Zg01dDS3G!s7$]Q1yO3S3H!#W1'!#B8W3HQ1x!#@C,!tTE!#H6,7!#AhD!u}R!#Aa86O6S3I!tjB!#DK'!{0&JQ2ZQ!#J[%]Q2XO3S3K!vKbK!vK1!t}:7O6S3L!v<G!#?CF]!#D~3!#H=P!#O,C!t1/!uG98!#GB/!wMAW!u1&2YO3Q2ZQ3J!w:'8!s$%!#FlBK4__x!#8u$Ki2L4__x!#F^$!#Db$@!s+$A!s+$Bi2M4__p!sb%M!#6#7!#74$f3!#Fo%0Q1Nf!#T/%3M!#71,3M!#84%\O2O2!s\&!#7=%f2Q18f3!#>F,3N!sa/N!sa$f!#[|%QQ1Of4!#95+6f5O2f9!#98'!#?P&f4!sw,O2f5!#Xc&!s+8!#H]&K!s+$L!#Hi4!s+$Mf0Q25!#BT'}O2S3O!u:&!#Yn$Q31Q34!#D`&3f1f2f4f9p,2RLO;!#Dm$i2N4z258!s4$Ni2O4H!s4'Oi2P4z25!#E,$Pi2Q4H!s4'QO4!#EO4Q2pQ1YQ2lQ2oQ2l!#Dx/4!#EJ1f0!vs%8!sC&!#E1%4Q2gO2S3PO2S3QO3Q!#D4$R1n!xe$R!#[^+!#E^46Q1EO3S3RO2S3S!sG68!#Z_$Q2MQ1E!#S{$!xS,TQ2fO3S3U!#<~$V!t5$!#MQ&0Q!t[+!tV$1!tV,!t873TQ1@O3S3W!y<%!sp,!ug+!tt%X!s3&!tC&Y!#B\$3P!#qA+!#pG86Q!#Fe'1@!yj$3S3ZO3S3[Q!#q:&!#Gr%3\Q2jO2S3]!u20!#Ic&j!s-&!#Is2!tZ$!uV$!tr%f0!|9%!ti%!ss+Hg01dgS3^!uU,3SQ2h!xI&!v=%6O2Q!#Ix%3]!#Nj9!#Nm5!#=<,!v<$_!#=-7!#4PE2TQ3J!#4P$!s7&!#\U'wO3!sB$!#5k'!#4^>!#4V$!t}'!uf&f0!#`t$8!#G`%6O2f!#fH&!~#+f!{j$7!{C$!s0%3R!#OB$!#\A93^Q!x#$!wQ$[g01eBS3`!{S1Ff1f0O5!wz$!#v+%2MQ1FO1S3a!z7%!#MI5fVS3bQ!#V,05O2S3cQ1Qf5Q3aO2S3d!#5%$!s;'!#x,%3eg01g=S3fQ3cQ3d!sF,!#Hs+1MO1S3gO2g01gfS3h!sQ$cQ1_p-0Q3cO2Q13!s1%Q3cO3eO3S3iQ2v!vv'Q!st0Q!s=%g01hLS3j!u]$!zJ$!#Xr$I!sN%S3kf5f5!#J1$!uE%lQ3aQ3gQ!#LY$!t&&0!#LV'!t0,!#J~,l!#K`&!#Ng$!#L-&3mQ1FQ1M!#K8&MO2O<O<O6f3O4Q3eQ1!#VkW!#^Z\!#W&'3n!#CKC!#v2+MO2!#AI'S3o!#=z'3o!#WHG2Q2`Q1Qf!sp&2!#3o0>f0f7f1!{9'i2S2H!#Zq$S!{E5!s+$?i2T2Hr!t0$T!s+$!wg%iQ!{O0MQ2f!{O82fO1S3p!{O9Q!{J%!{;+pO2S3q!{;12r!{;%rQ!{6&q!{672yQ2eO1S3sO1S3tO2Q!zl@!zG&3lQ3pQ3t!z=O3mQ2fQ3sQ2{!yu/rQ33Q!#P-3!sy,!#M95B!#M-%S3u!#MX<@!#Nk0!#9@&!#Mn%!#Mp5!#7@1!#ge3!s+$3_!#Mb-f3!sS23Q3EO4S3vO4!#MrCQ!#MmqS!s+$<O2S3wQ2ZQ!#Ms%!#Jj$HQ1J!#>G$xQ1y!#8_'!#J[<!#KjB!t2%!#MVO!t8;!~CH3!t8,!t6[L!uHBxQ1|Q!$%F,!#d-B!#4LOW!#4L,!#J[F!#<{$!s+$!#JK5!#J:C2Q1U!#IM%f4!s:,!#Z-%!#3q,f!s7'f7Q25f3!$&:%!#<01!sp$Qf3!u>%2!#IMXf!#3V$6!$3l'Q35Q34f1!#I9&9f2f3!#I5$9!#>y,P!s+$Q!#6l@!#6f-!}3%!#Cq'V!#C2,4f3!#DC&!u]$!#C>'O2eQ3Wg01hj!#Fg-!#h;$4f3Q3ZO2g01jDS3yf3!#Hf1Q1@f1O6!sR'!#FK2o!wQ$!s^72f!s^'<f0!#n?%?Q1=g01kZ!$6y%!#i@/Q1!#}I4Q2MQ1<O1S3zO2S3{!uP%cf1!#9/;!#O2$4O2S3|Q25f4Q3{O2S3}!#99%!s;&!t+&uO2!#9A$~Q3fQ3|Q3}!sI2!#9G01;O1S40O1S41O2S42O2Q3h!s_$|!#A_&|!#A_+|Q3|O3eO3!#9n+2!#:B05!{J'jQ25!#AW6f4f4!#AT%4O2Q3{Q42Q2w!|+,!s%,8!#:=9!s1/8!sS'!$9[%m4!s7%g01mWQ18!tQ&4O2i2U1m!s]$U!s+$R!v+$6!#B%&6O2Q3zQ41!#;oQ1<Q40Q2|O<OB!#;q+~Q2~Q!#f#&!#;q<u!#:t+!#:r13_f1!#:P4!#:K~!#:K9!#94$!#Kn$3J!#]h$4!#:3D!sz@43!#]h03I!#8{]2U!#8&D|!#[h&wQ3w!#<A-!#]t{!#\o'Q3L!#:>D!u:G!sz-!#:6~!#:6,2[!#mK-[!#P`$4!#9j-6f1O2!~G$!#3d$!#:A$!sF/3O2S44f7!s:%44Q1Qf3!sk%!#:9[3OQ2aQ31!#:,+8!#:,WO2!$4V$!v/$=O5O6i2V4E25!sL%Vi2W4G!s4'Wg01n;!#8-$g01oLO6Q!#\E-0Q!$\',0g020oS45!sV%O2!s;'2@S46!s;'!#YR5!sX+3!#Y41!sK06!sK,!$JM3ei2X1f!uI$Xo").
Qed.

Lemma runs_D : zruns DX 0 (Z.to_nat (dmax + 1)) = runs3 b /\ (forall r, In r (runs3 b) -> 1 <= r <= 30).
Proof.
  unfold runs3. rewrite dmaxc_eq. split.
  - apply zruns_ext. intros; apply DX_lenD; lia.
  - intros r Hr. pose proof (zruns_pos _ _ _ r Hr). lia.
Qed.

Lemma gl_sc4 : ob_BC b 0 = vR1 b 1 + vR1 b 2 + vR1 b 3 + 2 * (vR2 b 1 + vR2 b 2 + vR2 b 3)
  /\ ob_BC b 17 = vRA b 1 + vRA b 2 + vRA b 3
  /\ ob_BC b 18 = vRB b 1 + vRB b 2 + vRB b 3 + vRLONG b.
Proof.
  destruct (scan_facts LX lmax ltac:(lia) LX_ok LX_guard) as (_ & _ & _ & S4a & S4b & S4c & _).
  destruct (scan_facts DX dmax ltac:(lia) DX_ok DX_guard) as (_ & _ & _ & T4a & T4b & T4c & _).
  cbv zeta in S4a, S4b, S4c, T4a, T4b, T4c.
  unfold vR1, vR2, vRA, vRB, vRLONG, runs_of. cbn [Z.eqb Pos.eqb].
  destruct runs_D as [RD3 B3]. rewrite <- RD3 in *.
  pose proof (runs_L e0) as (L0 & B1 & B2). pose proof (proj1 (runs_L e17)) as L17. pose proof (proj1 (runs_L e18)) as L18.
  pose proof (proj1 (runs_L is1)) as Li1. pose proof (proj1 (runs_L is2)) as Li2. pose proof (proj1 (runs_L isa)) as Lia. pose proof (proj1 (runs_L isb)) as Lib. pose proof (proj1 (runs_L nlong)) as Lnl.
  assert (C0 : forall l, (forall r, In r l -> 1 <= r <= 276) -> lsum e0 l = lsum is1 l + 2 * lsum is2 l).
  { intros l Hl. rewrite <- lsum_scale, <- lsum_add. apply lsum_ext. intros r Hr. rewrite e0_is12 by exact (Hl r Hr). lia. }
  assert (C17 : forall l, (forall r, In r l -> 1 <= r <= 276) -> lsum e17 l = lsum isa l).
  { intros l Hl. apply lsum_ext. intros r Hr. apply e17_isa. exact (Hl r Hr). }
  assert (C18 : forall l, (forall r, In r l -> 1 <= r <= 276) -> lsum e18 l = lsum isb l + lsum nlong l).
  { intros l Hl. rewrite <- lsum_add. apply lsum_ext. intros r Hr. apply e18_isb. exact (Hl r Hr). }
  assert (H1 : forall r, In r (runs1 b) -> 1 <= r <= 276) by (intros r Hr; pose proof (B1 r Hr); lia).
  assert (H2 : forall r, In r (runs2 b) -> 1 <= r <= 276) by (intros r Hr; pose proof (B2 r Hr); lia).
  assert (H3 : forall r, In r (zruns DX 0 (Z.to_nat (dmax + 1))) -> 1 <= r <= 276) by (intros r Hr; pose proof (B3 r Hr); lia).
  rewrite (BC_split 0), (BC_split 17), (BC_split 18) by lia.
  unfold REPZ_3_10, REPZ_11_138 in *. rewrite S4a, S4b, S4c, T4a, T4b, T4c.
  rewrite L0, L17, L18. rewrite (C0 _ H1), (C0 _ H2), (C0 _ H3), (C17 _ H1), (C17 _ H2), (C17 _ H3), (C18 _ H1), (C18 _ H2), (C18 _ H3). lia.
Qed.

Hypothesis KZL : zt_kraft zL.
Hypothesis KZD : zt_kraft zD.
Hypothesis KZB : zt_kraft zB.

Lemma gl_TL : exists z, tree_facts z 286 15 (fL b) [] /\ zt_kraft z /\ (forall c, 0 <= c < 286 -> ob_lenL b c = zt_len z c).
Proof. exists zL. split; [exact TFL'|]. split; [exact KZL|]. intros c Hc. cbn [ob_lenL b mkblock]. symmetry. apply ZL1. Qed.

Lemma gl_TD : exists z, tree_facts z 30 15 (gD b) (ob_forced b) /\ zt_kraft z /\ (forall d, 0 <= d < 30 -> ob_lenD b d = zt_len z d).
Proof. exists zD. split; [exact TFD'|]. split; [exact KZD|]. intros d Hd. cbn [ob_lenD b mkblock]. symmetry. apply ZL2. Qed.

Lemma gl_TB : exists z, tree_facts z 19 7 (ob_BC b) (ob_bforced b) /\ zt_kraft z /\ (forall x, 0 <= x < 19 -> ob_BD b x = zt_len z x).
Proof. exists zB. split; [exact TFB|]. split; [exact KZB|]. intros x Hx. cbn [ob_BD b mkblock]. symmetry. apply ZL5. Qed.

Lemma lcode_used : forall j, 0 <= j < N -> 0 <= sym_lcode s j <= lmax /\ sym_lcode s j <> lmax + 1.
Proof.
  intros j Hj. pose proof (sym_codes s OP j Hj) as (A & _). unfold L_CODES in A. destruct MXL as [_ M].
  assert (sym_lcode s j <= lmax); [|lia]. apply M; [lia|]. rewrite NOFL. unfold ffreq. cbn [existsb].
  destruct (op_hist _ OP) as (FHL & _). rewrite (FHL (sym_lcode s j)) by (unfold L_CODES; lia).
  pose proof (zsum_ge_point (fun i => zind (sym_lcode s i =? sym_lcode s j)) 0 (Z.to_nat (nsym s)) j ltac:(intros; apply (proj1 (zind_le1 _))) ltac:(subst N; lia)) as X.
  cbv beta in X. rewrite Z.eqb_refl in X. cbn [zind] in X. pose proof (zind_le1 (sym_lcode s j =? END_BLOCK)). lia.
Qed.

Lemma dcode_used : forall j, 0 <= j < N -> sym_isdist s j = true -> 0 <= sym_dcode s j <= dmax /\ sym_dcode s j <> dmax + 1.
Proof.
  intros j Hj Hd. pose proof (sym_codes s OP j Hj) as (_ & _ & _ & _ & M). destruct (M Hd) as (_ & A & _). unfold D_CODES in A. destruct MXD as [_ MX].
  assert (sym_dcode s j <= dmax); [|lia]. apply MX; [lia|]. unfold ffreq. destruct (existsb _ _); [lia|].
  destruct (op_hist _ OP) as (_ & FHD & _). rewrite (FHD (sym_dcode s j)) by (unfold D_CODES; lia).
  pose proof (zsum_ge_point (fun i => zind (sym_isdist s i && (sym_dcode s i =? sym_dcode s j))) 0 (Z.to_nat (nsym s)) j ltac:(intros; apply (proj1 (zind_le1 _))) ltac:(subst N; lia)) as X.
  cbv beta in X. rewrite Hd, Z.eqb_refl in X. cbn [zind andb] in X. lia.
Qed.

Lemma dcost_link : forall j, 0 <= j < N -> dcostS b (osym_of s j) = dcost (ov_LD s) (ov_DD s) s j.
Proof.
  intros j Hj. rewrite dcostS_osym by exact Hj. unfold dcost, ov_LD, ov_DD. cbn [ob_lenL ob_lenD b mkblock].
  pose proof (lcode_used j Hj) as [A B].
  rewrite <- (ZL1 (sym_lcode s j)), <- (LK1 (sym_lcode s j)) by exact B. unfold LX, Len. rewrite tree_dl_TL.
  destruct (sym_isdist s j) eqn:Hd; [|reflexivity].
  pose proof (dcode_used j Hj Hd) as [C D].
  rewrite <- (ZL2 (sym_dcode s j)), <- (LK2 (sym_dcode s j)) by exact D. unfold DX, Len. rewrite tree_dl_TD. reflexivity.
Qed.

Lemma gl_dyn : ob_Hc1 b + ssum (dcostS b) (ob_syms b) + ob_lenL b 256 <= ssum scostS (ob_syms b) + 6.
Proof.
  cbn [ob_Hc1 ob_syms b mkblock].
  rewrite !ssum_osyms by lia. fold N.
  rewrite (zsum_ext (fun j => dcostS b (osym_of s j)) (dcost (ov_LD s) (ov_DD s) s)) by (intros; apply dcost_link; lia).
  rewrite (zsum_ext (fun j => scostS (osym_of s j)) (scost s)) by (intros; apply scostS_osym; lia).
  assert (E256 : ob_lenL b 256 = arr_get (ov_LD s) END_BLOCK).
  { cbn [ob_lenL b mkblock]. rewrite <- ZL1, <- LK1 by (pose proof lmax_ge_256; lia). unfold LX, Len, ov_LD, END_BLOCK. rewrite tree_dl_TL. reflexivity. }
  rewrite E256.

  pose proof (tp_opt_ge _ TP) as G. pose proof (data_dyn s OP (ov_LD s) (ov_DD s)) as Dd. fold N in Dd.
  pose proof (tp_stat _ TP) as ST. pose proof (static_by_syms s OP) as SB. fold N in SB.
  pose proof (branch1_lt (ov_X6 s) (fb_buf s) (fb_len s) (tp_opt _ TP) (tp_stat_range _ TP) HB) as LT.
  unfold ov_LD, ov_DD in *.
  rewrite (zsum_ext (fun c => arr_get (ds_dyn_ltree_fc s) c * (Len (ov_X6 s) TL c + xbits TL c))
                    (fun c => arr_get (ds_dyn_ltree_fc s) c * (arr_get (ds_dyn_ltree_dl (ov_X6 s)) c + xbits TL c))) in G
    by (intros; rewrite Len_eq, tree_dl_TL; reflexivity).
  rewrite (zsum_ext (fun d => arr_get (ds_dyn_dtree_fc s) d * (Len (ov_X6 s) TD d + xbits TD d))
                    (fun d => arr_get (ds_dyn_dtree_fc s) d * (arr_get (ds_dyn_dtree_dl (ov_X6 s)) d + xbits TD d))) in G
    by (intros; rewrite Len_eq, tree_dl_TD; reflexivity).
  rewrite (zsum_ext (fun x => arr_get (ov_BC s) x * (Len (ov_X6 s) TB x + arr_get extra_blbits_a x))
                    (fun x => arr_get (ov_BC s) x * (arr_get (ov_BD s) x + arr_get extra_blbits_a x))) in G
    by (intros; unfold ov_BD; rewrite Len_eq, tree_dl_TB; reflexivity).
  unfold ov_hdr.
  match goal with |- context [zsum ?f 0 19] => set (A := zsum f 0 19) in * end.
  match type of Dd with context [zsum ?f 0 (Z.to_nat L_CODES)] => set (B := zsum f 0 (Z.to_nat L_CODES)) in * end.
  match type of Dd with context [zsum ?f 0 (Z.to_nat D_CODES)] => set (C := zsum f 0 (Z.to_nat D_CODES)) in * end.
  match type of SB with ?x + ?y = _ => set (SBL := x) in *; set (SBD := y) in * end.
  match goal with |- context [zsum (dcost ?u ?v s) 0 (Z.to_nat N)] => set (Dsum := zsum (dcost u v s) 0 (Z.to_nat N)) in * end.
  clearbody A B C SBL SBD Dsum. lia.
Qed.

Lemma gl_EX : vEX b = zsum (fun j => Z.max 0 (dcost (ov_LD s) (ov_DD s) s j - 24)) 0 (Z.to_nat N).
Proof.
  unfold vEX. cbn [ob_syms b mkblock]. rewrite ssum_osyms by lia. fold N. apply zsum_ext. intros j Hj. unfold exS. rewrite dcost_link by lia. reflexivity.
Qed.

Lemma gl_ok : oblock_ok b (ds_lit_bufsize s).
Proof.
  pose proof gl_sc23 as [S2 S3]. pose proof gl_sc4 as (S4a & S4b & S4c).
  constructor.
  - cbn [ob_syms b mkblock]. eapply Forall_impl; [| apply Forall_osyms]. intros [c|lc dc]; cbn; lia.
  - rewrite (NSYM_osyms b) by reflexivity. fold N. lia.
  - pose proof (op_lbs _ OP). lia.
  - exact gl_TL.
  - exact gl_TD.
  - exact gl_TB.
  - exact gl_WB.
  - exact gl_blc.
  - exact gl_Hc1.
  - exact gl_sc1.
  - exact S2.
  - exact S3.
  - exact S4a.
  - exact S4b.
  - exact S4c.
  - exact gl_dyn.
Qed.

End WithTrees.

Theorem block_ok : exists b, oblock_ok b (ds_lit_bufsize s) /\ ob_syms b = osyms s /\ ob_Hc1 b = ov_hdr s - 3
  /\ vEX b = zsum (fun j => Z.max 0 (dcost (ov_LD s) (ov_DD s) s j - 24)) 0 (Z.to_nat N).
Proof.
  destruct (ot_facts s OP) as (zL & zD & zB & FlL & FlD & FlB & TF1 & TF2 & TF5 & K1 & K2 & K5 & ZL1 & ZL2 & ZL5 & LK1 & LK2 & LK5 & G1 & G2 & MX1 & MX2 & NOF).
  specialize (NOF HN).
  exists (mkblock FlD FlB). split; [| split; [reflexivity | split; [reflexivity|]]].
  - apply (gl_ok zL zD zB FlL FlD FlB); assumption.
  - apply (gl_EX zL zD FlL FlD); assumption.
Qed.

Corollary overlay_from_bound :
  (forall b, oblock_ok b (ds_lit_bufsize s) -> ob_Hc1 b + vEX b <= 8 * ds_lit_bufsize s - 10) ->
  forall k, 0 <= k < N -> ov_wpos s k <= ov_rpos s k.
Proof.
  intros BOUND. destruct block_ok as (b & OK & _ & H1 & H2).
  apply prefix_from_core. rewrite <- H1, <- H2. apply BOUND. exact OK.
Qed.

End Block.

Theorem OVERLAY_CORE_from_bound :
  (forall s b, overlay_pre s -> oblock_ok b (ds_lit_bufsize s) -> ob_Hc1 b + vEX b <= 8 * ds_lit_bufsize s - 10) ->
  OVERLAY_CORE.
Proof.
  intros BOUND s OP HB k Hk.
  apply (overlay_from_bound s OP ltac:(lia) HB); [| exact Hk]. intros b OK. apply (BOUND s b OP OK).
Qed.

