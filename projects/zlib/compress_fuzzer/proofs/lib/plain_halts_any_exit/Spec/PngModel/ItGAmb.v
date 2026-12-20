(** * ItGAmb — [amb_ok] survives a build's write-back (the [dyn_amb_wb]
      residual, ALL exits: accepted, rejected, overflow).

    OWNER: an earlier development run (inhabitation lap).  [amb_ok] (InflateThy, chain
    repair 2026-08-19) is the pointwise ambient contract of the codes
    array; inflate installs [codes_wb cs k (o_tbl o)] BEFORE testing the
    build's return, so preservation may not assume acceptance.  The walk:
    every fill writes an [it_here] leaf (whose [LeafShape] covers amb's
    op/val clauses and whose width is [len - drop], in [1,15] by the
    landed [CovInv] — which holds on EVERY [PreGo] path, acceptance only
    separates Break from Overflow); every pointer write is capped by the
    [it_enough] test it just passed (LENS/DISTS), or cannot happen at all
    (CT_CODES with lens bounded by [root0] — the guard premise; the
    uncapped exotic-CODES corner is REAL, see the counterexample note in
    the lane log, and the guard is free at the one real CODES call). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Inftrees Inflate InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  ItGTblRev ItGTblGeom ItGTblSortWin ItGTblCover ItGTblRepl ItGTblLeafPos
  GtUsedBits GtLenProv ItGSubCover.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ItGAmb () := KReplay.lz_vm "#$^eI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00C!t-q4Base4zarr!u/{4ItSt00!vT,4Init5Logic2eq!uHt!tG+6x_type!tG9or!tG}7CT_LENS!t-{8CT_DISTSC56Stdlib6ZArith6BinInt1Z2le!tK{5x_max!wz~root!uO>tK!}5?1!xB|x_codes!t-r;ItGTblCover8CovCtxOk!t2~6CovInv!t0vSub!t0$9SubLedger!t3~9LeafShap!{M|7it_her!t-s6ItGAmb4AmbE!}X|s_tbl!#5M73and00!|P@2!sD=8positive03!sKG1!#3'}mask!#3';3sub!sC=pow!u4G2C!v_8not!uM~len!#3hr=!~\%SortWin6sw_cn!u9~_work!u9~in7sw!t3w:!t3%Geom7it_massK!xp19Datatypes3nat!|7/!sE71!#B-z6ItStep!#@M}it_step!#4N}len!zA|s_huff!zA~!zA%offs!v@~sym!#4q<add!xk|s_countI!{C;4bool00!tk=lt!#6{=eqb!#>Uu!#@l&3Pos!tJ=mul!tJr9!tJ%Rev4zrev!tI<6to_nat!up~8CovBelow!|e~drop!t,~curr!t,~next!#5$~ow!xm=modulo!tLr4Base6c_bit!#K\v!#H9&8Gen!ypw!#IE/RootEntry!xo~used!vF~8Sub!u9w!vF0UnitStart!t3~5wmas!#RF~=bits_here_val!#H578eq_ind_r!|b<>pow_pos_nonneg!#L\74True!#:I=:pow!sf&!#CR;4list01I4!sj&9micromega:ZM!s1';!t#%!vE$!#^$3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Ix<!v>%1!sF<6option02!t3E4!t}I5!x9<8B!v;&C!{&@CZ!sT$Checker_soundK!|d72eq!uP>!#DM$1!t:A=!t:0C!{X<4fi!tS4!|]3!va7!}Q;2!vjD5Psatz06!sOK!tLO1!s{K4!y+>3Pol!wE/!#Z`5!zx7!#3I+!sDA!}iG6!zPI!sqG3!#9]q!#_E%AAmbE_of_leafs!#a]u!#:m-:pow2_pos_z!#D0<shiftl!tT~7!t0%1!voy8amb_fill!#Mt<div!uuB!#IT{7it!tk%4!tN1:!s,%_dec;Z_le_gt_dec!#:t16Specif7sum!#R9A2gt!#@<79False_ind!|$I6!sl86!#A&$!vC{8it!#U0$!#KMv5zzero!#I3{z!u/w!t,+=!v8'_spec!|Oy=!u9%_memb!#;87;ZifyClasses;rew_iff_!#VR?of_na!#v$<3max!t6B9and_morph!sOB!zY$ff!sLB5mkre!#IF9!uD%fl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#Fb;3nat!#GH7!t6+@!wI%_!#Z|$_eq!wS<8max!yt$!#CvD3!#L975False!$++zse!#5/2!#BD,andbK!~8{!#iB%2!t/{!$,S$!#t8{;it_rev_incr!v`=neg!#dA<4la!#8C|9it_enough!#9M~subsz!y9~!y9$3!t/~!t/$1!|jxtse!#<`w7mkCodeT!#NGA2!tJr9GtLenProv@sort_zzero_range!#P;73and01!#:c<ltb_l!#:c<8eqb!#9-%!#Ah9!#p6>7eqb_neq!#KOE7!vF|?!|/'_bounds!t[F:!sJ<!#YN$2!sjF2!#J#}!{:$!w;;=pow_le_mono_r!#;6D7!#R&=N!$&d3!#=5,orb!#7}{ENOUGH!$<s$!u8'4Bool!s'$;orb_false!#c#=!{A$g!$3f{<!tq&!$=^$!xZx<AmbE_point!$73s!#?_%tbl!$Fn}Pre!$DL}it_pr!xN|8CT_CODESK!v>~re04!u7{:it_find!$Cs}7MAXBIT!vA~!vA$2!#JA;!#fE&0!#B<~kraf!#RZ~_incomplete!vg~Pr!$=g}!z&+in!u9~Pre!#E\|!$TM%1!#;6<s!#JE|7it_sort!t-~!$5F~s5lbas!$Qh|d!t+~s4l!$,o}4d!t'~7x_match!#Io7!#|j$1!#I-77f_equa!#gs=geb".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** The per-entry ambient shape, and its closure facts. *)
Definition AmbE (e : Code) : Prop :=
  0 <= c_bits e <= 15
  /\ 0 <= c_val e < 65536
  /\ (Z.land (c_op e) 32 <> 0 -> 1 <= c_bits e)
  /\ (c_op e <> 0 -> Z.land (c_op e) 32 = 0 ->
      Z.land (c_op e) 64 = 0 -> 1 <= c_val e)
  /\ (Z.land (c_op e) 16 <> 0 -> Z.land (c_op e) 15 <= 13).

Lemma amb_ok_iff : forall t, amb_ok t <-> (forall i, AmbE (t i)).
Proof. intro t. exact (iff_refl _). Qed.

Lemma amb_tset : forall t i e,
  (forall j, AmbE (t j)) -> AmbE e -> forall j, AmbE (tset t i e j).
Proof.
  intros t i e Ht He j.
  destruct (Z.eq_dec j i) as [->|Hne].
  - rewrite tset_same. exact He.
  - rewrite tset_other by exact Hne. apply Ht.
Qed.

Lemma amb_fill : forall n t bi incr h,
  0 < incr ->
  (forall j, AmbE (t j)) -> AmbE h ->
  forall j, AmbE (it_fill n t bi incr h j).
Proof.
  intros n t bi incr h Hincr Ht Hh j.
  destruct (fill_pointwise n t bi incr h j Hincr) as [-> | ->];
    [exact Hh | apply Ht].
Qed.

(** A written leaf of known width satisfies the ambient shape. *)
Lemma AmbE_of_leafshape : forall ty e,
  LeafShape ty e -> 1 <= c_bits e <= 15 -> AmbE e.
Proof.
  intros ty e (Hop3 & Hdz & Hopr & Hvr & H15 & H258 & Hlive) Hb.
  split; [lia|].
  split; [exact Hvr|].
  split; [intro; lia|].
  split; [exact Hlive|].
  intro H16. specialize (H15 H16).
  unfold x15_bound in H15.
  destruct (Z.eqb ty CT_DISTS); lia.
Qed.

(** Small widths have bits 4 and 5 clear. *)
Lemma land_small_pow2 : forall w k,
  0 <= w < 2 ^ k -> 0 < k -> Z.land w (2 ^ k) = 0.
Proof.
  intros w k Hw Hk.
  apply land_pow2_zero_iff; [lia|].
  destruct (Z.eq_dec w 0) as [->|Hnz]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|].
  apply Z.log2_lt_pow2; lia.
Qed.

(** A written sub-table pointer satisfies it, given the value cap the
    write-site's [it_enough] test just certified. *)
Lemma AmbE_pointer : forall w b v,
  1 <= w <= 15 -> 0 <= b <= 15 -> 1 <= v < 65536 ->
  AmbE (mkCodeT w b v).
Proof.
  intros w b v Hw Hb Hv.
  split; [rewrite bits_mkCodeT by lia; lia|].
  split; [rewrite val_mkCodeT_id by lia; lia|].
  rewrite op_mkCodeT_id by lia.
  split.
  { intro H32. exfalso. apply H32.
    change 32 with (2 ^ 5).
    apply land_small_pow2; [|lia].
    change (2 ^ 5) with 32. lia. }
  split.
  { intros _ _ _. rewrite val_mkCodeT_id by lia. lia. }
  { intro H16. exfalso. apply H16.
    change 16 with (2 ^ 4).
    apply land_small_pow2; [|lia].
    change (2 ^ 4) with 16. lia. }
Qed.

(** The finish fix-up marker. *)
Lemma AmbE_marker : forall b, 1 <= b <= 15 -> AmbE (mkCodeT 64 b 0).
Proof.
  intros b Hb.
  split; [rewrite bits_mkCodeT by lia; lia|].
  split; [apply val_mkCodeT_range|].
  rewrite op_mkCodeT_id by lia.
  split; [intro Hc; exfalso; vm_compute in Hc; apply Hc; reflexivity|].
  split; [intros _ _ Hc; exfalso; vm_compute in Hc; discriminate Hc|].
  intro Hc. exfalso. vm_compute in Hc. apply Hc. reflexivity.
Qed.

Lemma zcount_nonneg : forall n i0 lens b, 0 <= zcount n i0 lens b.
Proof.
  induction n as [|k IH]; intros i0 lens b; cbn [zcount]; [lia|].
  specialize (IH (i0 + 1) lens b).
  destruct (Z.eqb (lens i0) b); lia.
Qed.

(** membership in the histogram: a live symbol's length has positive count *)
Lemma zcount_member : forall n i0 lens j,
  i0 <= j < i0 + Z.of_nat n -> 1 <= zcount n i0 lens (lens j).
Proof.
  induction n as [|k IH]; intros i0 lens j Hj; cbn [zcount] in *;
    [lia|].
  rewrite Nat2Z.inj_succ in Hj.
  destruct (Z.eq_dec j i0) as [->|Hne].
  - rewrite Z.eqb_refl.
    pose proof (zcount_nonneg k (i0 + 1) lens (lens i0)). lia.
  - assert (Hin : 1 <= zcount k (i0 + 1) lens (lens j))
      by (apply IH; lia).
    destruct (Z.eqb (lens i0) (lens j)); lia.
Qed.


(** ** One trip preserves the ambient contract — every exit *)

Lemma amb_step : forall ty c cnt0 st,
  ty = x_type c ->
  (x_type c = CT_LENS \/ x_type c = CT_DISTS \/ x_max c <= x_root c) ->
  0 < x_codes c ->
  CovCtxOk c cnt0 ->
  CovInv c cnt0 st ->
  SubLedger ty c cnt0 st ->
  LeafShape ty (it_here c st) ->
  (forall j, AmbE (s_tbl st j)) ->
  match it_step c st with
  | ItCont st' => forall j, AmbE (s_tbl st' j)
  | ItBreak st' => forall j, AmbE (s_tbl st' j)
  | ItOverflow t => forall j, AmbE (t j)
  end.
Proof.
  ltac2:(KReplay.run1z (kr_t_ItGAmb ()) [] "#61Jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000S10g000Ng001nS11g003Gg004fS12Q10f3g005@S13f2O1O3g006_S14Q!sD$Q13f3O1g0079S15O3Q!s@58YS16!s_$::S17g00:VS18!sD&<4S19f3O1O2O2O2g00=SS1:g00=oS1;g00>MS1<f4O1!sD$?mS1=f5f4!s4$AQS1>f6!s6$3g00C3f8f7f6f5O4g00DXf9g00F=S1?f8f6O2O2Q!ug$G]S1@g00I8S1Af8f0O2O1i201jpB1120f4Q1=f:f9!t5$JVS1BQ1BQ!u5$K1S1Cg00KOS1DO1Q19f;O1O2Q17!s2&Q!sF$L4S1EQ!s%&DO1O1S1FO1S1GO1S1H!t[%B!vM%g00LYS1If;!v4$N8S1Jg00NUS1K!st%O2S1L!sn+M!tD-C!s<%2O3Q!tt'!s;'Q18!tj-!s2$Q!tH+g00OWS1N!tP%f:!sS'1Q1;O3O1!sq$0!s+$!sB$<O1f0!sq$f0!sl$S1OO2!sd&<f!s_'pB1000i211l!vj$!sn/!tg+f!uF$PQ1OO2S1Q!s@$;!sk%O2!sh%!sc-7Q1;Q1<!uA'!su/;!sp%RQ1:f0Q1<f<!ya%!sF+g00P0S1Sf=f1O2S1T!v'&T!v#&!t}'21i!t@$!wZ+1f:g00QOS1UQ1S!vY%!tQ&!w0&2Q!|>$S3S1V!x#&TRS1W!sU:7g00V7S1Xg00WYS1YQ!s%Lg00X8S1Z!xk%[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1h!wM+:O3S1iQ1KQ1M!xB&j!v[&!~#+iQ1j!uh,0!y^+!z6&3!sN-!sm%CQ1LQ!{Q%kO1S1lO2S1mO3!w^%!|3,!zZ&!s$9g00XWS1np-0g00Z8S1of<f:!}w$Q1@Q1Af!y\$O1!}h%S1pQ1p!sC%!s@$1!s@,qi231xi243st'i251tn01123000310124!s'+5f5!|P39f=!~<-=!|P/!up'If>O1Q1J!uw'9f>!}QH>!}Q->!t#1!}L'=!sN'!}L;?!}L'!}B,?!}B2!}=1!|{'?!|{B>!|{2!|q,?!|q2Q1Sf@!|l%r!uF&r!|l0!|g3=Q!|b%!uj$!t8&!|b-Q1V!sA%W!sK:7Q1XQ!{+-=O3S1sQ!zy5s!zy5>!zy7sQ!z^2>!wg-!s$9!xm0?!xm2?!xmH?!xm-?!xm9>!sN'!xm;@!xm5@!xmH@!xmB?!xm<@!xm6A!xm%t!uF&t!xm@>!xm&!uj$!ye'!xm1?!xm+!sK6!xm3>O3S1u!xm6u!xm5?!xm7u!xm3?!wg-!xk9np-0Q1of@f>O2Q!#4&%q!#3]<0!yC,A!yC2A!yCHB!yC-B!yC9A!sN'!yC;C!yC5C!yCHC!yCBB!yC<C!yC6D!yC%v!uF&v!yC@A!yC&!uj$!t8&!yC2B!yC+!sK6!yC3AO3S1w!yC6w!yC5B!yC7w!yC3B!wg-!yC9!x=6C!x=-C!x=9B!sN'!x=;D!x=5D!x=HD!x=BC!x=<D!x=6E!x=%x!uF&x!x=@B!x=&!uj$!y5'!x=1C!x=+!sK6!x=3BO3S1y!x=6y!x=5C!x=7y!x=3C!wg-!x;7!~X'DfBO!~XJ!xk3E!xk-E!xk9EQ18fF!xk>G!xk5G!xkHG!xkBF!xk<G!xk6H!xk%z!uF&z!xk@E!xk&F!xF%F!xk6F!xk+!sK6!xk3EO3S1{!xk6{!xk5F!xk7{!xk3!sL$!w?%!~$;!wh'F!wL&!wh<H!wh5H!whHH!whBG!wh<H!wh6I!wh%|!uZ&|!wh@F!wh&G!wC%G!wh6G!wh+!sK6!wh3FO3S1}!wh6}!wh5G!wh7}!wh3!sL$8!zJ'O!}S:HfFO!}SJ!x>'HQ18fI!x>>K!x>5K!x>HK!x>BJ!x><K!x>6L!x>%~!v0&~!x>@I!x>&J!wq%J!x>6J!x>+!sK6!x>3IO3S20!x>5!s:%!x>1J!x>620!x>3!sL$8!tC&!|~7!wH-L!wH5L!wHHL!wHBK!wH<L!wH6M!wH$2!#7j%21!wH@J!wH&K!v{%K!wH6K!wH+!sK6!wH3JO3S22!wH62!wH5K!wH72!wH3!sL$8!z&'O!|^8LfJO!|^J!wv-N!wv5N!wvHO!wvBN!wv<O!wv6P!wv%3!wv&3!wv@M!wv&N!wQ%N!wv6N!wv+!sK6!wv3MO3S24!wv64!wv5N!wv74!wv3!sL$8!tC&!|>8!ve'P!veBO!ve<P!ve6Q!ve%5!ve&5!ve@N!ve&O!v@%O!ve6O!ve+!sK6!ve3NO3S26!ve66!ve5O!ve76!ve3!sL$8!yG'O!{[6PfN!{[N!w;'R!w;BR!w;<S!w;6T!w;%7!w;&7!w;@Q!w;&R!vn%R!w;6R!w;+!sK6!w;3QO3S28!w;68!w;5R!w;78!w;3!sL$8!tC&!zx3!v@'S!v@<T!v@6U!v@%9!v@&9!v@@R!v@&S!us%S!v@6S!v@+!sK6!v@3RO3S2:!v@6:!v@5S!v@7:!v@3!sL$8!xz'O!zS4TfR!zSK!vn'U!vn<W!vn6X!vn%;!vn&;!vn@U!vn&V!vI%V!vn6V!vn+!sK6!vn3UO3S2<!vn6<!vn5V!vn7<!vn3!sL$8!tC&!z-1!v+3X!v+6Y!v+%=!v+&=!v+@V!v+&W!u_%W!v+6W!v++!sK6!v+3VO3S2>!v+6>!v+5W!v+7>!v+3!sL$8!xf'!yr3XfVO!#=|O!vZ,Z!vZ6[!vZ%?!vZ&?!vZ@Y!vZ&Z!v5%Z!vZ6Z!vZ+!sK6!vZ3YO3S2@!vZ6@!vZ5Z!vZ7@!vZ3!sL$8!u`'!y^-!u6$Z!u6&[!ti%[!u66[!u6+!sK6!u63ZO3S2A!u66A!u65[!u67A!u63!sL$8!tC&!xh2\fZO!#cML1f\!ud&]!u?%]!ud6^!ud+!s0$<f^!ud>]O3S2B!ud6B!ud5^!ud7B!ud3!sL$8!tC&!wr1Q1Vf_!tl+!s0$<f_!tl>^O3S2C!tl6C!tl5_!tl7C!tl3!sL$8!tC&!wP0`f^!wPOQ1Vfa!uB+!s0$<fa!uB>aO3S2D!uB6D!uB5b!uB7D!uB3!sL$!sS$!w--!tE3bO3S2E!tE6E!tE5c!tE7E!tE3!sL$!sS$!v_1dfbO!#;gL!ts0dO3!tp5!sI1eO3S2F!u&5f!u&7F!u&3!sL$!sS$!vG+!t59fO3S2G!t55g!t57G!t53!sL$!sS$!v7/hff!v7K!tc9hO3S2H!tc5i!tc7H!tc3j!tc%jO1O2fdQ1>fkfjfi!sr&!yI%!sk%g00[XS2I!sR%Q17Q!s2%!#dV-!#9]%g00]6S2J!sQ':Q!s2%!#pl%!sj'!zU,g00^US2Kfk!sC+S2Lg00`:S2M!sm'B!sp$!s5$g00aXS2NQ2L!sZ,!x,,!#Io$2!$19$b5S2Oflf!$3q$cUS2P!s?%d5S2Qf1Q2Ifl!t0%;Q!sB+RS2R!sB0JQ2NQ2Kfm!s:+!s1,1O2Q2M!s<'f1O1n010!s#$20000!s41!#Sl5!ty&doS2S!xN2kO3fjO2S2Tg00fNS2Ug00fkS2Vg00hIS2W!uv+Q!w9,!#tu$JQ1H!w50!xF$g00hiS2XQ19flO1Q1A!wc$2TO!$88$!t^,jMS2Y!x$%;!yu-g00klS2Z!s@%!sk$!sD1mKS2[!s^8njS2\!s@%CQ!$6G+!s%nG!wV$!s$6S2]!sA;!sK/^O3!{C/!uT%!#?A30Q!v7'!uu/:!vq'!|5,!{y%!#yL&!sr$S2_Q!v=%!sv0!v5$g010HS2`!|@'2_!#9&-!}@'10hS2a!x#$!s^&O2O1S2b!}O&b!u-4!s$3!#4/+mfk!#4/Ge!tS1!|$-7!s2&!~h6Q2JfmO!~c,m!~c/mO!#::02Kfn!s>+S2cQ2M!sc'!~Y'mO1!}=$c!sP,!~T7Q2Ofof!}L$P!s5$!~E&oO!~E/Q!~@'!s=&!~@'p!s:+!s1,!~@&!s<&!~@ZQ!~;4nO3fmO2S2dQ2UQ2VQ!~+%!uN$!vZ-!~+1!vV+!y/%!~#%o!~#%!v?$d!~#1Q2Y!w?%!}B/Q2Z!s;%!sa$!s?0[!sT7\!t%%!|+,!sc-!yl-!tA3!t+/:!tv'!u:'Q!|+2!sr$S2e!tQ&!|+2!tN$`!y\'2e!|#5Q!{z%m!sT&!{z%f!za&f!t|4!s$3!zw3nO!zw,n!zw/nO!zw4o!s>+S2gQ2M!sc'!zw'n!zw&g!sP,!zw;p!zw6pO!zw8!s=&!zw'q!s:+!s1,!zw&!s<&!zwloO3fnO2S2h!zw0n!zw'!uu&!zw1!vV+!zw/p!zw%!v?$h!zw5n!zw7!s;$!sa$!zw2!sT6\!t%%!zw,!sc-!xi1!tA0!t+/:!tv'!u:'!zw3!sr$S2i!tQ&!zw2n!zw+!s0$i!zw<n!sT&!zw%j!zw&j!t|4!s$1!#7q+qfoO!$%3O!{M$!y[&:!s2&!{M,!tB+!{M,rQ2Ifq!ud%kQ2M!s2%!{M,q!{M&k!sP,!{M;s!{M6sO!{M8!s=&!{M't!s:+!s1,!{M&!s<&!{MlrO3fqO2S2l!{M0q!{M'!uu&!{M1qO!{M6s!{M%!v?$l!{M5q!{M7!s;$!sa$!{M2!sT6\!t%%!{M,!sc-!{M9!t+4:!tv'!u:'!{M3!sr$S2m!tQ&!{M2q!{M+!s0$m!{M<q!sT&!{M%n!{M&n!t|4!s$1!zC,sQ2Ifr!tZ%oQ2M!s2%!zC,r!zC&o!sP,!zC;t!zC6t!zC9t!zC1u!s:+S2p!s4,!zF&!s?$fu!zFlsO3frO2S2q!zF0r!zF'r!zF7r!zF7t!zF%!vB$q!zF5r!zF7!s;$!sa$!zF2!sT6\!t%%!zF,!sc-!zF9!t+4:!tv'!u:'!zF3!w=&r!tQ&!zF2r!zF+!s0$r!zF<r!sT&!zF%s!zF&s!t|4!s$/!#6k+uf!sX$!#WxH2p!y++!zf,u!zf&KfvQ2Ifu!yJ$!s1+!zq;w!zq6w!zq9w!zq1x!s:+!s1,!zn&!s<&!znlvO3fuO2S2t!zn0u!zn'u!zn7u!zn7w!zn%!vJ$t!zn5u!zn7!s;$!sa$!zn2!sT6\!t%%!zn,!sc-!zn9!t+4:!tv'!u:'!zn3!sr$S2u!tQ&!zn2u!zn+!s0$u!zn<u!sT&!zn%!$H7%2v!t|4!s$/!z+,v!z++wQ2Ifv!x`$!s1+!z+;x!z+6x!z+9x!z+1y!s:+!s1,!u}$wQ2M!s?'!z/lwO3fvO2S2x!z/0v!z/'v!z/7v!z/7x!z/%!vM$x!z/5v!z/7!s;$!sa$!z/2!sT6\!t%%!z/,!sc-!z/9!t+4:!tv'!u:'!z/3!sr$S2y!tQ&!z/2v!z/+!s0$y!z/<v!sT&!z/%!$D<%2z!t|4!u-/!#5u&yfwO!#5uI:!y#&Q2w!zB8{!zB6{!zB9{!zB1|!s:+!s1,!#5H%!s<&!z?lzO3fyO2S2{!z?0y!z?'y!z?7y!z?7{!z?%yO1Q2{!z?5y!z?7!s;$!sa$!z?2!sT6\!t%%!z?,!sc-!z?9!t+4:!tv'!u:'!z?3!sr$S2|!tQ&!z?2y!z?+!s0$|!z?<y!sT&!z?%}!z?&}!t|4!u-2!yU1|!yU6|!yU9|!yU1}!s:+!s1,!yU&!s<&!yUl{O3fzO2S2~!yU0z!yU'z!yU7z!yU7|!yU%zO1Q2~!yU5z!yU7!s;$!sa$!yU2!sT6\!t%%!yU,!sc-!yU9!t+4:!tv'!u:'!yU3!sr$S3!tQ'!yU2z!yU+zO1Q30!yU<z!sT&!yU$3!sm$7Q3!t|5!u+,!#4l&}f{O!$8sO!z''~!z'6~!z'9~!z'0p+01@!s=+!s40!z1&!s?,!z4l~O3f}O2S32!z40}!z4'}!z47}!z46!te$!z7%}O1Q32!z75}!z77!s;$!sd'!z:2!sW6\!s;$!z:-!sf1!z=9!t27:!u&-!uI'!zC2!s{+S33!t]&!zF2}!zF+!uj$3!zF<}!sT&!zF%4!zF&4!u07!u86!w{2!sY%3f~O2S35!w~0~!w~'~!w~7~!w~:A!w~%~O1Q35!w~5~!w~7~!vr+A!w~4!sW6\!s;$!w~-!sf1!w~9!t27:!u&-!|Q,!w~4!s{$S36!t]&!w~2~!w~+!uj$6!w~<~!sT&!w~%!$C4%37!u07!u6'!#3G%p+01B!wp%!$m^N!xZ7BO3!t<%!}Z0!tO'1Q2J!t[+!x`2!ts1!xc1D!xc$!t-%1!tF8C!tF%BO!~&5!s]'!y,3!s>+!t1'!y01!s]:\!tT+!y6+!so5!y98!t>;:!u[-!ss+!y?8!t%$S38!tl,!yB1!ti+`!w-&BO1Q38!yH;!sH$!s],!yN%!$FB%39!uE7!uK,!wa+E!wa+C!wa:D!wa%C!wa:C!wa:C!vI+E!wa7C!wa:C!wa4!so1!wa<!t>7:!u[-!ss+!wa8!t%$S3:!tl,!wa5C!wa/CO1Q3:!wa?C!s],!wa%!$G5%3;!uE7O!~/3Fp!wB$!~/I!x=+G!x=+E!x=:F!x=%E!x=:F!x=:F!v}+H!x=7F!x=:F!x=4!so1!x=<!t>7:!s8,!ss,!x=8!t%$S3<!tl,!x=5F!x=/FO1Q3<!x=?F!s],!x=%!$IF%3=!uE7!uI&g012CS3>g013gS3?p+01J!sV&IO1g015LS3@p!x$%O3!sA,Q1H!tG&!xA$;!x:8H!x:%GO2S3AO6!x=6G!w^4!t<+!vO0I!vO%BO3!xE0!se'!wh7G!wh+I!wh+!vY1Z!uN'!#M`$!s5'!#9%%!tG0C!t01!ts,2N!tY/!u$$!s~-!ww-3B!sO,!y&+!uc-CQ2]O1S3D!sC&0!yM6JO1O2!$bM$:f!uz'!xF&g016kS3Ep+01L!sV&K!||+If1O2!#G0/!t4$3>Q!sX%!xc-O2!v%-3C!xT-!u_-JQ3Ag018OS3F!y'-!zA%!uX$S3GO2O6!t4$!yn3!un/!t+%!s`/O4!wU$NQ3G!ut&!wE&2N!tD%:4S3HQ2WQ2N!tJ/!w=-!$=C'Q2O!s<'3!{d1!{l,!#5',!|z$H!#5'Fp+01A!v^$!uS$!w8/!uS%I!|>-K!|>/I!|>=J!|>%I!vW%!|;4J!|;:J!|;2L!wF%I!|;2J!|;>J!|;+L!|;?J!|;1J!|;2!tG&J!|;7J!|;/J!|;2J!|;3I!sO,!|;2JO1Q!|3@M!tS%K!|63!$so&!{W%O!sT&N!zB+L!|1B!v|0!uw-3J!sg&J!|1+!v6&!xQ7K!xQ%JO2S3LQ!|K+L!|K+!uh$S3M!|K1!tK-!xc/!tF%!s`/!|K,M!|K'J!|K+LQ!|F2L!xH1!|F4J!|F=g01;U!ti$!uM$!zm6KO!#=A8K!z&+M!#=A6!s]6\!s>'!#=A0!so1!~0-!tV6!t>2:!s8,!ss,!z$,K!yJ/!tW8!#=/&!~O$K!#=/>K!s],!#=/$N!|Q%3N!u37!tR+1;!yY$!tj$!wm$Yp!|p,O!{A$Q3O!t=$L!s%:DO1O1S3PO1S3QO1S3RO1!s$%S3SO1S3TO2O2f!x#4L!x#:L!vg+N!x#7L!x#:L!x#4!so1!up+S3U!tY3M!sz&S3V!t\3M!sk+O!t\7M!t\:M!t\4!so1!tZ+W!wO6N!wO+!u/$S3X!wO&XQ!vk%S3Y!#Qv+Y!sz&!u8&Z!u83P!tG+R!u87P!u8:P!u84!so1!u8+[g01=>S3\Q10!u=$0!uI6R!%Vh%3]!uA&]!uA&i261zpB0126g01=\S3^Q1M!s\&Q!|#%:!sq$MO2S3_!t#&!s|+!sF,K!s^,!$lb%!#6c'00!$l3'!sl$`g01>DS3ag01>`S3b!sa,TO1f1O3pB0000i272Ha!tl$7Q3`Q3a!sm'K!sX0!t;0!sR$^!#9l+!$q;$!u0,Z!s[+!u01!s>$U!u06!tG%!ts&!sL$V!ts/!tm=!sR'!tm:1HO2S3c!ti,!#?z$!tb%j!tS1S3d!tV01H!tO3S3e!tR1j!tC1S3f!tF'lO2S3g!tF-l!tF,m!tF3h!tF1l!tF5i!tF1m!tF3j!tF'!#ZB,Y!v4%!tR-!sC-!$kI'!we-!sF/!$fw'!wm<!sT/\!}z%k!wxF3k!wq;!},$]!y`1!s;%^!y`4!s>%_!y`B!sL%`!y`H!sR+O2S3l!tp9!#C#,_!v{9!sl-!v{8!sF%a!v{J!sT%b!tb%m!v{Gm!v{410g01?DS3ng01?dS3oO1g01@PS3pQ!s3&A0S3qQ10f!t7$rg01ANS3sQ10!sE%lS3tg01BPS3u!s;'C;S3vg01CZS3wQ3wg01D:S3xg01DZS3yQ!sQ&Q3vQ!sG$Q!sB$E>S3z!sB;bS3{!u#%FMS3|Q10!#>C&O2S3}g01G0S3~g01GWS4!#p3$DO2S41O4g01H:S42O7S43Q!t29Q!t,$Q41Q3~Q!t-&HO2S44O4Q!sa%5O7S46g01HZS47Q3wO1Q!uC9!t2A!t+&;O2S48Q!u&$I<S49!tN&48O3S4:!tE+;!u$B:g01I_S4<!t#&3TO2S4=!sf&O7O8g01JF!si,xO2S4>g01JhS4?f0f2g01KZS4@Q2Pg01L4S4AO2S4BQ12!s9&Tf0f2O2Q4AO3dg01M@!u:%f1O3S4CO4S4Di284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!zp$!#;~$Q!#<%-f1!vB&EO2S4FQ1:Q4E!#;}%!{,-;f0!#3p%`O1fbO2i2<7__arith!t7$<i2=6__sat4!s6$=i2>!s6%5!s6$>i2?!s6%6!s6$?i2@!s6%7!s6$@i2A!s6%8!s6$Ai2B!s6%9!s6$Bi2C7!s6$10!s7$Ci2D!s7&1!s7$Di2E!s7&2!s7$Ei2F!s7&3!s7$Fi2G!s7&!ts%Gi2H!s7&!tt%Hi2I!s7&!tu%Ii2J!s7&!tv%J!#AB%QO1f1O6i2K2_H!v{$Ki2L2Hd!s2$L!%h|$n2011!#wf$12!s/&i2M1!sW%Mf0O1!#F/7!#Eo1:!s8,!#EL+!#H++!#6<,!#CQ$4G!#FE+!#Ij4L!#Ij-LO1Q4G!#Ij>L!s],O2O1S4H!#Ij$4H!tB/!s$,S4I!#Fx7!#El'3S4J!uM0O!uM+M!uM:O!uM%K!#G6+!uM5M!uM/MO1Q4!#L9?M!s],!uM%L!uM&L!tB/!uK,MQ!#G58!sR$Q!uM%N!uM0R!uM+P!uM:R!uM%O!#GK+!uM5P!uM/PO1Q4O!uM?P!s],!uM%P!uM&P!tB/!uM,Q!u%0S!u%+Q!ti%R!u+6S!sA%S!u+&Q!u+7Q!u+/QO1Q4S!u+?Q!s],!u+%!%w]%4T!tB/!u&'U!sm'!#Iq0!w\&!vs&V!#><$4V!#4z%!$9F$!st%U!u]+!uB&W!u]6V!sA%X!u]&T!u]7T!u]/TO1Q4X!u]?T!s],!u]%Y!u]&Y!tB/!u]'ZQ!#L\%!sA$WO1Q!#Lc7V!#Lc%4[!uh&[!#7d'0126Q!#LY-!%8i$!#LN1!tC$!#LN5W!uw%\!#JG>!sO$X!#JGH!sR'O2S4]!#L9=WO!#L95XO!#L98Y!sv%^!#L<CZ!#L<MZ!s{%_!ts3cQ3dQ3eQ3fQ3gQ3hQ3iQ!#Io7]!sg%`!#Ir:^!sF%aO!#Iu<_!sI%bO2S4c!#I{I!#Gb$4d!u_F4dO2S4e!#I~=aO!#I~5bO!#I~8c!tH%f!#J%Cd!#J%Md!s{%g!#J%C!tL&h!#J+:!so&iO!#J/<e!sI%jO2S4k!#J5If!sZ%l!w5GlO2S4!#PC1p-0!s%+!~:$!s%&g01M_S4nQ3og01N?S4!s-$kS4p!sD%OTS4q!sR$\O2S4rQ!s?$Q!s:&[O2S4s!s4'ZO2S4tO3S4uO3S4vg01P=S4wO2Q!t0$Q4oQ!s~'PiS4x!s1%QR!s-%R3!#It&4y!sy'`O2S4zO3S4{!tH1^O2S4|!s:'rQ!tF%}O3O3Q!t@$3nQ3oO1!s7$!#Lk+RQS4~!sY$!s+3g01RoS50Q10O1f4Q!#M:$4O2S51O4S52f4Q!sD&O4f2!s2-1!ss0!sh,!s6%!sn%3O2S53!si/O4!s41Q!#NA%Q3t!#MH9SMS54!#JV8!#KzU!#Mh%EQ1L!s+'!#d#$55!$S'%56g01T1S57Q48!#L'&58g01TXS59!t&7f6O6S5:O7!ta;!s]:7O6S5;!u><!#NQV}Q3~!u['!#fY'!&;5'5<!u['!#Mm&S5>!tl;8O6S5?O7!sF;9O6S5@O7O7O7Q!#PV't!wZ\!wQ&2S5AQ4<Q41!tq+B!t,`56Q57Q5A!su+C!suC46!t?D!wb\!tV-D!u-BA!x:$!#Tf'5EO7S5FQ!#Ta^48!sz$!#TQ&5AO3S5G!t0+H!t`BG!w_$!#TA-!s$'Q4>Q4DpB212!#Pl$!#Pb$:!#Rs$i2N4__x!#Ag$Ni2O4__x3!s4$Oi2P4__x4!s4$Pi2Q4__p!#SS$Qi2R4__p!s^%Ri2S4__p!s^%Si2T4__p!s^%T!#88:!#sp-f2Q1;O3f4O2Q1B!&9O%!#Dv-!#4^$If6O2f7!#DS$Q1:f2f!zT$J!sl&4f3!#EW$5IQ17f!%d+$S5KO2S5L!sw2!%`j$f5!%0n-!#Um&5f6O2S5M!#;z$5M!#Ui2!s+;12;!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!$yg%2Q!#|I'dO!#|I,dO!#|I0dO!#GE$3!#H}5!#<{$5!sa-!uG+!t$,!#|[?g!sh%O!#|[2e!tD%!#|%%i!sT&hO!#zR&f!#|[Ag!tp/!u@,Q4l!sg&!uj$!ug,!#|[8e!#|[$dO2S5P!#|[+fO!#|[&!#@s$5Q!#|[0!tK-!u~-!tF&!s`/!#|['5QQ4m!#|S$5P!#|S2!t=$!wR-!#|S2d!#|S6Q!$&C'!um%O2!#SM/d!#SM'f!#sA0!t~,5NO!$+-0d!#sV%!vo0!su6!#G?%dO1fIf@fDffp+01XO=!~^$<!s+$!s2%>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#3H$E!s+$F!s+$G!s+$H!s+$I!s+$!#[f&U!|n$6!~^$Ki2U3Hrl!s3$U!#[a<!sF$M!s+$L!sLCf0O1n21!sD'2!s/$!s'$!vI,aQ1!$&P$p+01K!wu%!#PE&K!vO+!%t,&!#P|$3O!|+$Q!t4$6Q14Q3UQ!#Zq%!#R1+!sm+M!sm+!$-&$5R!x^%5R!#3[%!#4w$3VQ3WO!#SF-!#yp&!#yG$5S!sA-Z!sA+!x5$P!#yG6!s`'!s>-\!s>'!#yG0!so1!#Sd&5T!uH;O!uH+!#\d$5U!uH&U!uH&S5V!#[O1!#z|&S5W!u=3Q!tL+S!u=7Q!u=:Q!u=4!so1!|h+!t<1R!sK+T!t<7R!t<:R!t<4!so1!t:,!vN6S!vN+!#YC$5X!vN&X!vN+!#^w,Z!sz&!t+&V!tu7U!tu:U!tu4U!so+W!tu0!ss-V!ss:V!ss4V!ss+!%g@1!uh3W!uh+!#Xq$5Z!uh&Z!{Z'0!tQ0X!tQ:Y!tQ4Y!tQ+[!tQ-!sY-Z!sY4Z!sY+\O1!u&=[!u&+!t$$S5[!u&&[!u&4\!ss&!t72]!t7+_!t7$!$&i5!tC3_!#]1%5\!t;&\!%g:'!#]13!#yX$!#]11!t8%!#]14!#x,%!#TT;!sL%a!#]-Ma!sx2!#]'2`O!#]'5aO!#]'8b!tmC!sL$c!#]$Mc!tm7!#\}K!#AR%]!#\}:g!z''!#\z9h!sF%!#\tIi!t<%^!uSF5^O!$#q>jO!#\q5kO!#\q8!%R`$5_!#\qCm!#\qM!%P@$5`!#\qC!tL&a!#\q:!so&bO!#\q<!%I[$5cO2S5d!#\qI!%LG$5e!w2Ge!w2410!#Z0&!#Z+&Q3r!#XBA!#Q5/!#UZ\!#|g&!#|dB!#Ps/O7!#O1BQ1!#z~-!#4>%4E!#4,$4E!%tA4!#zv+mO1foO!#y0$!#DG~^O1f=O6i2V3Hlr!u,$Vi2W3_H!#Pe$W!#D$&1!$qq&!#D$1i2X3_H!s3%X!#D{GK!#EIlQ1BQ4JQ4MO!#CS8!zT$PO1O3S5f!sH$:!s;,!w0&!&75+!#N?0P!{3%g!#Ci+!#;G4NO!#q$,NO1Q5g!#q$>N!s],O2O1S5h!#:$%h!tB/!s$'S5iQ!#Cc8!sR$R!uM%j!uz$RQ4U!tm&!uX'T!uX+R!uX:T!uX%k!#Bn+!uX5R!uX/RO1Q5k!uX?R!s],!uX%l!uX&l!tB/!s$%Q!#Bh$!t~'V!t~+!tf&m!u%6!#@q%n!#Bz+!u%5U!u%/UO1Q5n!u%?U!s],!u%%o!u%&o!tB/!u%&!#uZ-XO1!#?T=W!#?T&p!su&p!#?T<!#x'$5q!#?W2!#t&$!#7H$!#tS/000S5r!#?K5Y!#9D4S5s!#?N;!$=i%!#7,-S5t!#?Q/!#uy$5u!#?T2Y!tj/!#;,1S5v!#?H5[!tj7w!#?K;!#DH%x!tm3y!#?QA4aO2S5z!t~,4!#;,+!#si/!tw${!#>w;a!tN%|!u&5}!#:n6|!vg5~!#>}/!$<e$60!#?$2c!vg/g!tn261!#>q5e!vg662!#>t;!#sS$63!tm264!vO'iO2S65!vO-j!t_,!$E2266!#><;!#]H$67!tj58!tj667O2S69!tc3:!#b{-!#b~30!#s+1!#rI&]O2S6;Q4u!#r9%S6<!sP&6<!#rE6Q!#r@9!#qQ'5!#qK%5O2S6=O4f5!#r8O5!s6'1!s_/!sm%3!#r%EQ!#q|P58Q5;!#p`=?!#pEQ5>Q5@!#o3<:O6S6>!#o3H!#nND!#my~!#myD!#p^%FO2S6?!#lJ&6@!uq;;O6S6A!umFF!#Eme!#n''!#n$C!#Em2!#n&J!s+$N!s+$O!s+$Pi2Y4__x5!s4$Y!s+$!#_c$R!s+$S!s+$Ti2Z4__p!sL%Z!}iB!#ml-3!#ml$5O2Q1Bf6!s?$!#<--f4!#me$f8!#>b&!#m`&5f3O3Q!#mK36O2S6Bf=!#>E$6BQ17f6!#mX1!#=1'f6f7O2S6C!#=%$6C!#HP2!s+A!#mc<Y!s+$!#mi5!s+$Z!%Xk$18!#5|%!#ok$6D!#@G+!#h&$eO!#n+,eO!#n+0!#lf%!#@V'5O!#m#-S6E!s>&!sq,!#mu?h!s\%F!#mu2!&2<&!#mC$j!sT&iO!#kl&g!#muAh!#8[-!u1,Q67!sg&!u[$!uX,!#mu8f!#mu$eO2S6G!#mu+gO!#mu&!uk&H!#mu0!tK-!u~-!tF&!s`1I!#mx'6HQ69!#mx$6G!#mx2!t@$!wF-!#mx2e!#mx6S6JQ!#m{'!us%O2S6K!#I?/e!#I?'gO1O3S6L!x}75OO!#n%0!s]$;O3S6MO2S6N!t4-!s~-!z$,!u<,I!sD&fJf@fDfgp+01Qp+01YO!#PW$!#Pu~V!#n>-!s+$!#n7~!s'$!#n/+Np+01LO2O1S6Of0!yH%!~w-6O!~n&O!~n&g01U<p+01P!sh&!xZ$!w7$Pp+01Ff0O4Q1@Q6PO1!#J2&!|k$!$hE$!#LD$!'=4$6!#nz%g01VdS6RQ3X!#5h%5SQ5T!}Y%5fQ5i!tS%1;Q5UO2f7!{=$!$hh3!$Ht1!sE-[p!$iJ,!s>-\!s>'!#do0!so1!zz+!t\$WQ3[!#C3&!#L>&Q!yx+!$Gs$6SO2S6T!#QU1!#lB5!u,$S!t<+U!u,7S!u,:S!u,4!so1!#NU1!#Yg$!u-1U!#NF$!#N67!$G+$!#N31!s~$S6U!#fg5!$g>2!#fg8W!#``A!$EZ/!#fX2!#Oq$6V!#N,2!#Oq-!#8e-X!ta5S6W!#N<5!#P$66X!tg1^!#H\2Y!#N&A3k!v^/4`!tq24a!vM@4b!vFAc!vF8!xl%!#ix1!s;%!#ix4!s>%!#N9%Z!tZ>!sO%!#i{B!$DA/!ta,3m!u}0h!u}3i!u}Aj!tBAk!tB1!#B@%!#dYT!#E_943!#Fk:3O6S6[O7S6\!#FL'4;!#E&GQ!#D6&BQ1!&o$$6]Q4F!u>-!#B%$Q!%s>%I!wD&!$p^$!s5+feO!$^&$!#::~!$tm$!#::-!#bZL!$Xr0Q!#<V'!&n[+!#BU0!#6:%^!#7U+O2!#7R7!#]V&OO1Q6^!#]V>O!s],!#;%$_!#:l%_!#8-6!#80%jQ4QQ!#7d89p!#}G-!$VK7!#5y%`!#7d+!u<5S!u</SO1Q6`!u<?S!s],!u<%a!u<&a!#8=4!u:&mQ4ZQ!#8<4!uB&!tr&b!$Xz0X!wh+V!wh:!$T1$6c!uR&W!uR7W!uR/WO1Q6c!uR?W!s],!uR%d!uR&d!tB/O!#:i/!s>$ZO1!#:p5Y!#:p=!$VW$!#:p1!#`9-!#:m-!$wZ%!#:mA[!#zVM!#`B$6e!#;#=!$W4$6f!#;#2[O!#;#8!$xY$6!#^W3h!#;&5]!#;&6i!t|7!sU'O2S6!$|c26k!#b@Bd!w&/5|O!#zJ<!#9p%lO!#zMJ!$US$6!$wCF6mO2S6n!#;k=dO!#;k5e!w/-5N!#;YCg!xmB5O!tO84l!tH/67O!#y`<!#QA%oO2S6p!vED!sZ%!#}l$6q!vEGqO2S6r!tt21!#<37!$SV-2O2S6sf1!#`N+S6t!#`FC!#^,+5H!#YtH!tY&1:!#9k$S6u!~O+f1f2O!#xp1!s+$Nf0!v#,!yP&gO1f@!#;u~!#;u%X!#O1~!#O18S6vO2g01XJS6w!#6^'3XO2S6xg01XjS6yQ3XQ6v!#Ug$!z$$6x!s[$ZMQ2Wg01[lS6zQ!sf-!#Mg'O2!s=/5UO2S6{!#UC$!#<P$O!#Z6,OO1g01\IS6|!#=9,!v9%!'16&6{!#PF%Q!s<%2f0p+01Gf1O8!xZ$@g01\iS6}Q2WQ!td7P!td3!#8L'P!t<+!#x{%S6~!tz-P!tz/PO1Q!tu+!s_4Q6~!tu&R!s<%2f0O6!'ao&!#CD&!&u|'p!$=C+S70g01^IS71Q1Sp+01!''p$72!#Vy%TO1!wB$_0S73Q17Q!s@1S74g01_PS75!s@2O2Q!sW%!s}%U!}<$76!sI&!#x=$75Q!s82!sV+Vf3O2S7!#_R&!#Mc$78f0Q78f!y}%1f0O1!sj$!sL0g01_lS79!sr,Wf4O2S7:!sL&WO!&8_$7:flf4f3!#>{+;Q7:!tS%7:!#bX&5qQ5rQ5sQ5tQ5uQ5vQ5wQ!#ti=5zQ5{Q5}Q5~Q60Q61Q62Q64Q65Q66Q68Q6:!#e0+!#4d2!#4ED!$^iP4O6S7;Q5EO7S7<!$[V`Ag01`K!$\O,7=!$YK`1Q4<!$Zw,7>!tv&?!#idOQ!#hv,Bf2Q17f!#em%7@!yy$!$W/$!#IT$f2!x]$5KO2S7A!#:>-!#79-!#L>-1;!y[&gfDO2S7BO2Q7B!#_~+f?f@O!%'&$!#7Qw!s+$MO!$QP%!{K$Q7:!#Y[%g01a2S7CQ11!{?$Q11!sN%f0!u+&Yf6O2S7D!sW&i2[4cnt!|N%[f0!&|,$p!$%9&<!s0&O2fiO6!#GO%!sI9!s:'f5!#GV$;O3Q7C!$j9$aNQ2W!sQ&YO1O1S7E!vg,YO1g01boS7FQ7DO5!t2$!u'';O3!tj$6f0Q2NQ!sI%1g01dIS7GQ!sn2Q7DO!~9$Hg01eh!sE5!t0%!uA+7H!vU'g!tq-!'t=$7I!sb,ZO1f7g01i!~x,f7O2S7JQ1:f7Q2NQ1;g01i]S7KQ7IO1S7LO2S7MO2S7N!z+%!sS3j=S7O!t2$!tD+2S7PO2S7QO2S7RO2g01jZQ7JQ7N!s+$Rg01kC!s1$JQ4@p-0Q7JO2!u8$ki!#?U'!vZ$!vU$3!s4%!wM%lNQ6uO1i2\1y!sD$\!sJ%f7f7Q4@Q10f7O2Q7MQ7Qg01ll!sw'!s%-2N!t'0!s18!#A/'!sz$g01mR!tR+n5Q2N!'u8%4O2i2]1m!s]$]i2^1n!s1$^!v3$;!se%Q1;O2Q7LQ7Pg01nYS7Sg01o>S7T!td,7KQ7K!t\:7T!so&7Kf0O1!#Mr%3Q7IQ7PQ7S!sA$!sr'2W!sa0K!sC$O!#fo%!s<%g01o]!wz,!s0-!t~&!x<,O<O<OBO<O6g020JS7U!x]2!#v?&:!s>4!z]%P!s;-!#:5,!tJ,;!sR0!%a^&!ym/!#N;%0!#PZ/!z&&V!#P]2!#Nh5!s>$!#Nh$7W!#Nh17X!#Pc5!#Nh67Y!#Pf;!#Nh$7Z!#Nh17[!#Pi/!tO&\!#Pi2]O!#Pi8!%$F$7!$5o27^!#Pi5_!u#7_!#Pi;!%$~$7!$H81S7a!#PiA6lO2S7b!#MP,m!#Pl=!$dS$7cO2S7!$H21S7e!#Pr;!#uY$7f!uG5g!uG67fO2S7h!u@3i!#Px/!$NR$7j!#P{2g!wA-6F!tq3k!#P~5i!w/7l!tf6!#Oo-7!%Q727n!vo'oO2S7o!vo-q!#QA=!'&1$7pO2S7q!t|3r!#QD;k!s]%s!u/5t!vo7sO2S7u!u$3v!$%}1!$&'9!#62$!$4t1x!s+$!%$a'dO2S7wO3S7x!$5>0bO2S7yQ4t!%$S'S7z!stCeO2S7{O3!sq1!z3$|!sq/!sn&!sw>7|!sl3aO2S7}!sl0!$6m,!$6qO3!#Tf%7O2S7~O4f7!$6q/!sS17Q6=O4!$6~41!s\07!s\4!#Uw-6O2S80!sW/S81O4!$7Eu@!$z[C57!%&L+3PO1S82O2S83!$22'!#H;W83Q3~!%&x+Q!$7[$!$6Kv!${r%!#JD'84!#I}F!uV/!$6OB!%-UvEQ55O1S85!~^$86Q!%-F/87Q6A!w@[6!xA,3QO2S8!s},9!$<|U!#OO8<O6S8:!$=?<=O6S8;!$=?I!w#P8!v5Y5=Q57Q!v&+!u-;>O6S8<!{]?89!sb;?O6S8=!{N{!$>s/kO2S8>!$=:G8>!$=:1!tk}!v|,!t`A8!t`S!~^B!~-/!#UyB!~}Hg020lS8?!t-&5AO3!$@q7!$@sT!s+$Yi2_4__x!#d8$_i2`4__x7!s4$`!s+$!$A/5!s+$Zi2a4__p!s`%ai2b4__p!s`%b!#>DM14Q1Bf7!#Rf%1f3!#Iu+!$A_$!$A=%!#QE+1O2S8@!#h:$4!sA%!$B;,7!$B;$;O2S8A!s=-f4!#u2%!#u5-f8O2S8Bf<O2f=O2S8C!sv48!$9`$8!$@7+f9f5O3f?!td+!sN%!s;$@!s;'8!u7$8!$vn&8E!tG27O2S8FQ17f!'g7&!#CV$f9O!#SI4!$D7&!#CQ-!s+D!$C/B_!s+$`!#[8$!s+$!$C;5!s+$a!s+$bf0!#O$&!#D^&!#HY%iO1O!#y|6!#E$$8!%]P&!#Fd$8H!vR+!#yH%i!#z#-iO1Q8!%]S?i!s],O2S8IO1S8JO2Q17Q8J!tH/O!#|V,!t>&!tV'!xB&K!tY8!$6i/i!$#4'!sz+!s[,!$@1$i!#h|-!sV$!#MZ,!tt&L!uH'!uu&7!sb-!$Ey35_!$Eg2!'Hb%!$E5%n!t`&m!#jO'k!$EgAl!u:/!th,Q7s!vs'O1!u7/!$Eg8j!$Eg$iO2S8M!$Eg+!xw$!wY/N!$Eg0!tK-!ul-8!$ES+8NQ7u!$ES$8M!$ES2k!#me'!t+$O!$ES2i!$ES78OQ!$ES'!u_%O2S8P!x%78GO3Q8KO2S8!&`j%f?!$<v%!#WS,!vX3!#nC$i!{j/!sP,!u1,f?fHf@fGfNfRfkp+01]p+01fO!#d&$!#df$!#d`ki2c!%iO%!#8P$ci2d2z!%j6$di2e2H!s2%eO4O5!|k/7GQ!#a;1!s0'f7!#]U$!#YK/!$&j$!#YH1!#Zm%!#S+$e!#{I=!#Y_'!#{>?!#Yy/!$&^2[!tO2!#Y0+!tO'j!tO?!#Y/&!tOA!%]g3!#XC?5|!#~j/!&$$+!$$k/!tY37c!tRAd!u{8!yu%!#XP$8R!#WU2f!u~-!$$g/000S8S!#WU5h!#WU58T!tX0!#XF/!sF$U!#WC&7O2S8!#_G,6o!ur,r!tM3!$Bt07p!tF5!$Bm0!#Wh/!sF$Y!$>:9!#S[<!sB13r!$%E-!s2/!s41!s2/!#tIC!#GUKLQ1LQ82O1S8!#by$8[!#D]3!t2V!#DO'8[O3!#O$/!s}+6[!#DTI!#s]'P!#;b&N!#BU%!#B9$3!x@/!w\$!$@U'g021OS8\Q7G!#m{+!'\]$!#3c'j!#3c'jfGO2O4f?f@O!#4G$!#sNwi2f2Hm!s2$fi2g2Hz!s2$g!s+/O2i2h4Hgt!#iq$hf0O1i2i1si2j1gn200112i0002101211112j!s`$ii2k2Hi!s\$k!s+$!#hr$0Q74!v@-2Q2Rg021lS8]!#:W%!$A^+Q!#<a%!s=%!s;,O!+Uj,S8^!s?-4Q1;O2S8_Q2PQ4@Q2Pf0O2S8`Q12Q2PQ2RQ!t6+!%tb+R!t6/R!s;,!t6/!s<-!t3%f0O3Q2P!t#6!$|J+T!t#/T!s;,!u71a!s?-!t&-!&QW$2PQ1ng023ES8bf1Q2!tn'UO1!$$K-S8cO2g023cS8dg025DS8eg026cS8f!${5,!sc+O2S8gQ2NQ2M!su+!tb,h!t4-!#A6$U!#?V'!$A}/!$|E,!#>y$UO1!$-p4!t>&i!vC,!tZ0!vC,U!to/!t_,O3S8jQ!$/x'8i!t1/6bO2S8k!$/N,!t'$N!u/-!$/N'!$D11O2Q8k!$/N%W!s<%2O5S8lO;O1!wB%Q8bQ2Q!#8_%W!s<&0f!}b'WQ1V!s-%8h!sv$!u6+i2l4hit0n0112l!&z5&S8m!wn$8GS8n!{c%8eS8oQ8gQ1Ip!x=,p!%#`0O2!xy+9CS8qQ13!t_+N!wA8g02:eS8rQ1YQ1hO1S8sQ8j!&|n'!x1-!#sJ$!uW,!s?'!&|?0S8t!z/,Q1JQ8mQ8tO2S8u!wT/8uO2O6S8v!#EF$w!ud$<FS8xQ8l!td$=gS8yQ8eQ8gQ8hQ8m!wr18iO2S8zQ8vQ8tQ8pQ8wQ8iQ8jg02?HS8{Q8lQ8pg02@aS8|Q8v!u2-8zO3O3O;!u321Q!t@3!{:T!tQ$Q!y0%!t&-10!s42!&\2Di2m4HhitpB112mf1!#3I5!&$'+S!|+/S!s;,!#4J5S!#5W,}Q4AO3!#34+T!#34'!$5M$8~Q2PQ!#5n'8c!#4}32!zK'!s^&YO1!#4G4Q8bQ4Af1O2Q8d!w#$!#3r&!$Mb+!%+R$90!#3r+X!#3r/9!sO-!w^&X!w^+X!w^+X!w^+X!w^+X!#3r6!t>&2!vl,!tZ0!vl,X!to/!#3r/93!#3r+9!$<X8!tg0!{Q$94!#40,!sE$N!uE-!#40'!s_4Q94!#40%!u5&2O5S95O;S96O!#436!#KL,!#4'%ZQ9!uj$7O2S98O2Q8n!ye$oQ90!#3\%!#B3$99!vb,!#3\-Q!#3W'ZO!#3W,!v~28rQ8sQ93!#3J2X!#3J0Z!uX/!#3J19!$;x&!u;$JQ98Q9:O2S9;!t7/9;O2O6S9<!vw%=O2Q8xQ95O!}~'90Q91Q98!w&19!sT$>Q9<Q9:Q99Q9=Q92Q93Q8{Q95Q99Q8|Q9<!tv-9>!#36?!t6,!zVT!tG%95!#36fn5HmxeqpB112n!#37-!zJ%V!}[+!{b&?!~\$f!$L7$@Q1AQ96f!+~P-9@eQ9@e!~%5Q4A!~&5W!|N+!#::$9A!~&,W!~&1B!#3>,!$Xr'!vR&!%VJ/!$X{,!vR%W!~&7!t>&C!~&,!tZ0!~&,W!to/!~&1D!~&-C!$IB/ZO2S9E!}l-W!}l/W!}l/!u20!}l%E!}l&!s<&!}l$FO;O1S9G!}l6Y!}l+Y!}l&YQ9B!{G%H!}i0A!}i&!$\[$9I!$[g0!}i5Y!}i/W!}i8D!}i3W!}i1Y!uU/!}i3J!#8P+!}i$HQ9JO2S9K!}i0K!}i%L!uH%M!}i&F!}i,AQ9BQ9H!w#19CO2S9NQ9LQ9JQ9IQ9MQ9CQ9D!}i$FQ9I!}i$L!tv-9N!}iA!t6+!z=T!tG%!x3%!}[1S9O!}lSepB012n!}b&9?g02B=S9PO3Q9HQ10Q3\Q1!+:<%p+!$8W1O!+:_$!#lH&!#<&,Y!|~1QO1S9R!#VV$9R!$7W-O!$a8%g02B!$9c/!t<+2K!$Bg+!tL2!#c^$UQ91O5!#9Z&O1fg!${d+;Q9!$ZU%97!s`02g02DGS9S!#Yr&!t-$[!sl&[Q9QO2S9TO2S9!%h<%9U!yw&!$9_'1!$Pi2\!t%%S9V!tN,!t#%]f!u~$WO2S9X!st$W!$m=$!sK/^!$Xx$fr!$>u$f1n20!%Q$+!s-%0!#Yd,!tS$9VQ9X!#Qa-f0!u;&\!wU,Z!wU1YO2S9Z!$=]&!tJ$\Q9ZO2S9[O!+`w&2Q9[O3S9\eQ9\!#av/!#`M2Ip!#`M17Z!#avC^!$ehM!+D1%!#_05!|A%!&]v1!#aV'!t^,`!#b,C!&]gH!sR+!t^5!$;Y@!$v[/7c!th,h!th>5]!taF5]!v::!#49$g!v:1!#ag'!tP,m!tP>!sU%j!v:H!sR+O2S9!&D<86q!u}0p!tS,u!u}?a!u}GaO2S9!$~;1!{E$!$Vjm84Q7>O7S9_!#_}'9_!#}QHS9`!t\&!#3<+f!#=9$1BQ!#{V&2O2S9a!u;0!#xT%S9b!#3m'lO1!~A&l!~A,j!~A/O2fAO!$du}i2o6heq_L!&ZF$!%`3&Mf8Q9!$KL&!#66$2!#W+$9UO3S9ceQ9cQ7VQ7XQ7YQ7[Q7\Q7^Q7_Q!$E+=7bQ7eQ7gQ7iQ7jQ7kQ7lQ7nQ7oQ7rQ7tQ7vQ9`Q!v?-k!v?+k!v?,i!#5Z0dO2!$h9~!$Wf%oO2O4i2p3Hwr!s7$p!xn'7f0!#K&+!#9+$eeQ9e!#Bi+!$tc$2!#R`/!sC+\O!yD$!#Rn1!sD'^!%Dt%!#Rf4f1!#CI+!#G`']!#F+'!$Kk$9f!#Cb%!$Iy$9g!#?n%!+U|$!#Cb5_!#Cb-]!#Cb6!#G@'!t:0!#G@+]!tO/!#G@0h!#DD2]!#DD0_!#Ah']!#DD4i!w'&_!t;$f5Q9iO2S9j!#DC/j!#DC$k!wM%l!#DC$!$iO<!vC&m!#Sx7]!t\/!sw%n!#I2,]!#I2-]!#I2-!s_4Q9n!#I2%_!s<%2O5S9o!#F%+f!{C,]!{C1pf5!t419mO2S9qQ9kQ9iQ9gQ9lQ9mQ9hQ8{Q9oQ9gQ8|Q9k!vq-9q!#F?@fQ!t5%!t2+!v;+!wm-!yN+!y2-!tF%9oO;S9rO!#PvUq3Hg!#],$q!#Pt+!{a']!&<E%9s!#\J$!#6s+!sN&!$tQ%9t!sF%5J!#6k$S9uQ6u!sL,!&<s$9v!sL$S9w!#:7%9wQ1:f3f!#<b'g02Db!#C7A12]!s+$^S9x!t_&9u!u7$]!s+$^S9y!$ud'_O1f5f1!$$O%!s9,O2!}m3^!|Y+!#@{%!s2$!%8d$!w?%^O!#3G3!si1_!si+_!si-a!si-!s>$!#m\4!sj-a!sj+!%ae$9z!sm&!$~F$9{!sp&aO!#`%7nf1O1!#3W2d!#3W-b!#3W?b!tM+b!#3W-b!s;,!#3W2|!#3W2b!#3W0!&9p+b!#3W4}!#3W%!&=o$f:Q9}O2S9~!#3W/~O2O6S:0!~^$:1!#3WB!%&@$:!#`Q8b!t\/!sw%3!#3W,b!#3W-b!#3W-!s_4Q:3!#3W%d!s<%2O5S:4!#3W'!x@+!vq0O2S:5!#3p+!+b1-2S:6f:!tM1:!tp$7Q:0Q9}Q8oQ:5!x}&!$[0$:8Q:1Q:2Q9|Q8{Q:4Q:8Q8|Q:0!wD-:7!#4&?:5Q!tG%!tD+!vf+!x@-!z4%b!#4&'!tl%Q9|Q:4O;S:9!#4&Vr5Hsame!}m$r!#j3/!{x-`!v^+`!|d-b!|d-!&`f$::!#^@$AQ!#^@':9!#^@/:;eQ:;!#^@1nQ4A!|A5c!|A/a!|A@!}h0!|A,a!}}/!|A0:<!|A3a!|A1c!w@+a!|A4:=!|A&c!|A%9Q:=O2S:>!tp/:>!|A%?!{H%@!|AC!#3q$:A!|A8a!t\/!sw%B!|A-a!|A/a!|A/!s_4Q:B!|A&c!s<%!|A$C!#<r+z!|$,a!|$1Df9!t41:AO2S:EQ:?Q:=Q9{Q:@Q:AQ:<!{n$CQ9{!{n$?!vq-:E!{n9S:F!tO,!t8%!t5+!v>+!wp-!#7#'!y5-!tI%:CO;O1S:G!#\#Xr!{g&::Q9PO!']i6!y?&!%Rl3!s>$!u_'O!%Rl3!s]6!u:+!$C%0!so1!$C}6Y!t>;:!z|/!{a/BQ17Q4f!tZ,!sv0!tW,`!yN-4f!$F5>a!#;K-O1S:!#[C%:H!u37!#MP&!#5i,9}O3fJ!uL3!#:X%3S:I!w#3b!ug+d!w#7b!w#:b!w#4!so1!w#<c!xW:c!se+eO1O3S:J!tY3!s`'S:!$H`3c!t\&S:LQ!%M:0!sx+!vO7fO1!#4_2!&Pn%2!sH/!s?'!#4_0O3S:M!%J41e!uS:f!tY+h!w'7f!uP+N!uP3f!w-4!sr1!uM'!%Zu/!uY-j!uY-!$~~$2S:O!sC,f!'~g50126S:PQ3\Q2PQ4A!#CY%!sz5f!s8/1;!sp3i2s1b!su$s!#a{&!sT$!$Op$2R!t}$!t_$Qg02EBS:RQ1;O1O6!vm&g!%P}\!{d4!{I,S:S!~50dO!#@U/!~5'g!{h,!~55b!~5/bO1Q4!&4<?b!s],!~5%!'$u%:T!|A7!|C:!|',!u50e!u5+c!u5-63!|D,!u55c!u5/cO1Q63!u5?c!s],!u5%!#ib%:U!|o5S:VO2Q!|$$!%kn%:!zm,!{%,!tw,F!{k,O2S:W!{h8!tz'fO1Q6F!tz?f!s],O2S:XO1S:!'&L%:Y!|G5O!%PU0iO1Q:Pg02EdS:Z!#C:%!sA,!zl%[Q9!|`$!#P?/R!zX%!#:~%!,V'&2f!z/$\O1S:]!#P&%!sC+1f0!,V>$!sh'!%6G$9P!$TR&S:^Q:]!sF,3f2!sF0g02F!,zc$2f0!#Pc;!%-T%S:_!u'&:^pB1!s>$1!s>$`!}~2!#l`/j!#^a%j!#@P+hO!#az/O2S:a!#6X&f@Q:aO3S:beQ:b!#l~/!$UN$:c!#m%2!+}i'!#l>1!$YA%!#fo-S:d!#m;5l!$K_5:e!#m>;l!s~2!sU$f!#mA/!$]&$:g!#mD2l!ty5!s>$m!ty7!%S}6n!ty7!%S}<!&J8$:!%S}2:k!&OjL2!+NH%S:l!#lN,!sF-2!sF%!uL0!sF/!-62'!uT1m!#lp0!sW-4!u'%n!u_5o!u_6:n!wS5p!#nZ-2!$sy$:q!#n]126!wS4!s>%7!sV%!$Pc2:s!#nr428!wV7t!#nu:28!t%%!%$_2:v!w>0!tU0wO2S:x!wA3!su0y!wD8!sI%9!sI%zO2S:{!uH3|!wJ6!s]%:!s]%}!uS5~!wJ7}O2S;0!uL2;1!%j^[!%i|+g02Fa!$p3U1!$QU/O6!$QJHS;2!u&&6]!#6c&!#B8$;3Q8\!v\/!#pD,QS;4!%Ec%!v['!#|d%!s5'!~Z%!#lt~!#lt$!t0%MO4!#8B%9PQ:[!%D#$!s4%!#Bh1k!#Bh3!$b6/!#Ca7!#Bj0!#6{$!#;''!,0/%2f0O!'L5$M!#Bi`!&#V9!u:/cO1Q:=O3S;5!%F_$!s>&dO!%fP$!#Wy-!#Wk&!&1u%!#Q\$c!#Wk?c!#AU-!#Wk+c!#Aj0!#Wk,;6!#q%'!&0E$f!&$+$;7!t4/;7O2S;8O6S;9O2O2S;:!#W2B!#cn$;;!#W27!#Xh+!#OH%S;<!#W2,!sE$N!#Lw,!#W2'!s_4Q;<!#W2%e!s<%2O5S;=!#`M4!v80O2S;>!#=y+c!#=y-f;!tJ1;;O2S;?Q;9f0Q8oQ;>!#]Q%!$bJ$;@Q;:Q;;Q;6Q8{Q;=Q;@Q8|Q;!+:M&eO1Q;?!#`I9!+#[DB0126!$7r&|!yD/!#eH0!s?+O2S;!#[H/;A!$n:$!%Gx%!xM%!#EL%f0!t%&;6!t}-!x~1!s?,O2S;!$<5/;CO2O6O3g02GES;D!zJ0!#K0+d!zJ/d!s;,!zJ3E!t9&f!tR+!s0$Jf<!s?,O2S;F!tR0FO2S;G!$4M';F!uI'!su9;FQ;GO6S;!#Vk%;HQ7OQ;FQ1J!tC/!t>/I!#Gb/!}%2!#KX+e!u]/e!s;,!u]1!t%&gO!&6M/Jf=!s?,O2S;J!uZ0J!x1'!#I~%Jf>!sU&!%jC$;!+%2%7f0!uD$K!uD,hO!#SH5!ym%f!#I%$!vX+Jf2!sk%2!sk$J!sk,!&8A/O2S;L!v1&!#Gc-h!#Gc%h!|h,f!|h/S;M!~J%N!#Gf'>Q;NO3S;OeQ;OQ7UQ1Jf!#`z&!#Gh$;P!tT,!$yo+!sB&QO!%Ls,;PQ!s7%2Q!%N6$!s7&S;RQ;Q!%Lp,;QQ;P!sO+;RQ;P!%Li,Jf@!t3&!#Hy%!tL'j!tL+!$yq&10Q:cQ:dQ:eQ:fQ:gQ:hQ:iQ!#F0=:lQ:mQ:oQ:pQ:qQ:sQ:tQ:vQ:xQ:|Q:~Q;1!%+W7!%+Z<!s%$!&Qt8YQ1YQ8sO1S;SO1S;TO2S;U!sJ08sO2S;V!s^1gO2S;WQ!'Ei$!%D>&;X!t49;SO2S;Y!sh1hO2S;Z!%D~/;[!tt<;TO1S;\O2S;]!sB&;Y!sc1^!sc3!%F@'7!'Gp&7yQ7!u$1_!s[3!t,0!s/%Z!u]3`!s[4!vP';V!tb1a!sP4!vf';W!sP1b!u44}!uz'{Q4s!sP-c!sP&!s/,!sb'!t=+!tp+!uV+!v<+!w&+!ws5!u<0!wE/fO2S;d!s:'!%I/$S;e!v2-!t'4!wS4!x8,!$@@$!tA3ZQ!sw7!w]?W!sX8!uz,!vp4!x@0!w&%{!sj9!vx=!t_9}!sh4!w>=!w59!'OA8!s$_!$x0E9!$x00qQ10f8O2S;ff9!$wx,9!$x:/2!sk:6=!sO1!%M73!s+/7~!t0;f9Q5!s,%!t513!tz69O2f6!tw;!%Mbt!#N_@9Q10Q8[!'H:$;gQ4<!s:&6?!s:&h!%ASG!%JA-82O1S;!#:h%jQ57Q!sk+!%Ev<6A!t/A!so&g!%@_+!%D@w;g!%NU/!#R=C3~Q;j!%D@h!'Pg$!$~aL!$EL9:!$~{A[Q3~Q!&`H'!t6Dg02Hn!s?6!t25g02IRS;k!y$35<O1S;lO2S;mQ57!tJ,g02J2!t%5;kO5O!&cG~!&cG$EQ3!'mA$;n!t^&S;o!y3Bn!%Ixn;nQ57!||&;m!%+b+!%Sc%;p!%I4'S;q!%UD~!%UD1;p!%U+0;rQ8;!%U+Y!sr%!%z[+;s!%TyQ!x>F86!t++tQ8<O7Q!%R+$O7S;u!vVq;r!tvX8!'[&0!sj;!%TN9@O6S;v!s[RAO6S;w!wcBmQ!'[9/;x!vU%!tp=;s!t>;BO6S;y!%TV~~Q;m!#7<G!uM%!}\-S;z!tcZ6!%bfA6?!t90S;{O7S;|!z3D!&oRC!+5WH!'^h%4!%U@0S;}O8S;~!%UH0!%UP`!s+$_!s+$`i2t4__x8!s4$ti2u4__x9!s4$u!#f>$!s+$!%U\5!s+$!+F$$bi2v4__p!sl%v!#P%V!%xs+Jf7f1O2S<0Q1J!$HZ%<1!#T:'8Q<!%xv&f9!s:,0!+[E,7Q1Jf8f2O!&/'%7f1f9!sD%:f3!%Sn%f=Q17f:f5!s?%!#wu&7f6!#y#'!#zk-f;O2S<!ss$!+F4$S<3O2S<!,vl%f<Q1Jf9f!+nW%!%VD,;Q1;O3!-[v$!s:+f8O3S<!'aL5<O2S<6fCO2fD!#Wb%!ss/<!$-H0f=f9!s5$fFQ1BfG!tl$!ua%O!$$B0f<f9O3f!&rv'<6Q17f<!%WK&<7Q!s%%!sA/JQ1Hf=O2S<8O!%W%R!s+A!%WGN!$OT$!$MI$!%WSG!s+$v!%WY02:!#^=&!#r>$!w<'!#sM,!#qT$<!$<=%!#re%<:!v`+!$$Q$28!$%0,!s3$<9!$%0=28!s],O2S<;O1S<<!zR$Q<<!tH/!s$'S<=!t>5^O3S<>!s>'!tn'!#pS$<?!tq,3@!sY+N!sN/!#z\+!tW%!u$'!uU&7!s_-3DO2S<@!s>$!&v752;!u?%A!%WN1!#uj$!%WN&2!#a\%2<O!#jK%2:!%WN@2;!v'/!tz,Q:}!vh'O1!uI/!%WN729O3!sH%2S<B!%WN'!xl%!wN/C!%WN/!tK/!v%-<;!%WN'<CQ;0O2!s1$B!%WN1!t+%!v{-!%WN1!s<$!%WN,S<!~8+7!u_0!}e-!tT/9O3Q<!-<6%1;fPO2S<E!#5;$!#a%$!#ur$!v\-1JfP!yr1f?fP!&ro'2:!vB&!u-/!#nn$!s0%!|6'!t,7fEf@fBfJfOfQf[f\f]fafzp+!$Pg%lOMpB!%X,t!s+$c!s+$d!s+$e!s+$oi2w2H!st%w!s+%!}?1!#93$F!&@n$4l!w<$!#t_'gO!#t_,e!#t_/f!wn$G!sV$!%9</!sb'h!sb/f!sb13O2S<!'Y}%!$Y2-!sc+j!sc/h!sc15O2S<I!sc+!#vh,f1!#ty@!#TQ$<J!#ty7!%]O/!zD%KO2O1S<L!%a>-!%cR-!#t|'!sb6MQ<K!#u#%k!s?%2S<NO5S<O!#u&4!%^i/O2S<PQ9dfA!t<1<JO2S<Qf!#r?&kO1Q8oQ<P!#tu%!$1t$<R!vW,i!vW16O2S<SO2Q<J!#o\+!%`41!#o\&i!t^/!#o\/8{Q<OQ<RQ8|!tY0<QO3S<TO3O;S<U!#uwTi2x3HenpB112x!$V:'!y$+i!y$/g!uO14O2S<V!w>%W!$V3$HQ10Q1@Q6}Q!x-0!w^%<N!&R#-!$Nk$x!t@&<W!#@j%0g02JVS<X!uf&<TfI!$O%5!$;g%3Q8QO2!sC8!vA'!#;J%!#;M0!zW,Q8PO2Q8OO!#C',!sL'!xv'jO!%5w5!#o+%S<YO2Q1:Q<Y!sG$!+m193S!+lx&!+l~%<!&F#$<[!|a$N!u93!-3C&S<\!#6{1!sA$5_O!',V0!sV'O2!v,5kO!$JG2!so%kO1Q5`!so2!sS'O2S<]!v/;l!v/7!$;1%S<^!v/&^Q!uT%S<_!$L%1m!t`:!-$5+!#7~$0!|k%`O3S<a!tu0!,{p&!#::31o!sj2!+1c$<b!u^2o!w#+c!u\:20!u\6!ta%O2S<d!u\&d!u\+e!u\+!#;l$1!tX23!tX%f!tX122!tX+g!{O523!vI4!tV%3!{J'25!$OL5!s]7\!s>'!$OI/!so2!#Hp4!tV/!t>2:!s8,!ss,!#FC7!#\[$<h!tl,O2S<i!tl8!#FC&3O1Q<h!#FC>3!s],O2S<jO1S<k!#FC%k!uK7!~A<24!xZ74!xZ'!%jY%<l!xZ+mf\!v@34!x6+n!ws34!v[+6!ws74!ws:4!ws4!so1!ws<5!tY+o!tY35!sh+7O1O3S<p!t\3!sc,q!t_35!t_&S<r!tb,!sx1!w-B6!w-7!uB&S<s!w-&s!w-+t!#3@027!{u:8O!#EA-3S<uQ1BQ!#KJ$<>!t{,!sN1!v]5!ss$9!sK+;!wu79!v?+v!v?39!v?+w!tB,!su1!v=@:!v=7!tx&S<x!v=&x!v=&f!'{7/2;!t6+=!u,7<!u,+y!u,3<!z#4<!sr+>!u&0!sv-=!zt:=!uz+z!sv,=!sv+!/H71!ux3>!ux7!tR&S<{!ux&{!ux4[!t&&!ta8@!uV4@!t^+!/;%%!'y`=2Nf0!tb5!s^&S<!&y^%<|!tb&pB!&~=$!$U@+2CO!'b152NQ1!$=6-f!$wA$<}!sv&}!sv0S<~!'?x/!t#+O2!t%:f0O2S=!#Rm$Q=0!st1=1g02L5S=2!ss0Q1H!$3Z-2C!$3Z$2CQ!$3Z&2AO!$T?2=3O!#^C&YQ=3O3S=4eS=5Q=4!$TB-!vP%S=6!$TB1!u;'!$TB22!$4d$=7!$KP1=8!$TE42E!$Mr5=9!$TE:2!,M@%!#UL,7S=:!$RGM!,CJ%S=;!$RG8!,E\$=<O!$RJ<!,9-$==O!$RM2=>!$RM;K!sZ%?!ub5@!ub6=?O2S=A!u^3B!$RP/!,4O$=C!$RP2M!w\4!s>%!+l'$=D!u'3E!$RP5O!w\7F!$RP;!+4y$=G!u#3H!$O|3!$$Z%!$$R+!#i=?8Q!+ug'1MO2S=I!#{D'!#hu8Q3_f!+qv$<S=!#U;$!$NB^oQ!{s%=6Q=8Q=9Q!z%>=;Q=>Q=@Q=BQ=CQ=EQ=FQ=Hp!'>\q6[Q45!#pU,45!$RSI=K!#jO&Bf1!//k$7@!#do3QS=L!$RD%!#4A%!xP-!s2,p+02!%C[lo!&2`%!yh%0eS=!#5}1j!$Ah+CQ<ZO1S=NO2S=O!#8{%1KQ=!,2&$Q=NO3S=PQ6!$Qc%2E!&gJ+S!s6$!#5p%E!#5p+C!#5p4!$AG'f[Q=QO3S=ReQ=R!#5m/!sU$!#5j2E!#5j9F!#4g1!%Q@72G!%Q@L2G!#5a4!#5^A==!t~/=?!#5:=!#3c%SO2S=T!u,>!sZ/!+C%$=U!u8F=UO!%P7=!#4Y$!#5-2O!#5-9!'~V$=V!tt?!sO$Q!%PIL2Q!v{5!$]~eQ84!}dKW!$]9+8!}]8X!$\{-QO!$\{/Q!}X%C!}Xn!w@7!#<{%!z41!x5-H!x57I!x5:!#<D%Y!x5DK!x5N!#<e%!&oN1!#77Y!#:ID!$8#+!$1p^41Q3~g02L\Q10Q=Ig02M?!-gG$!&T~J!$/>F!&7M&41O3S=[!$%sG=[!#=$+<[O2S=\!$#?'!#~}DS=]!{9$Q!'+M%!-us&!#F~22O2S=!#\{%=!#\{&!y+/!{p%S=_f0Q=Zf5f7!{PCi2y3Hq!sK%yi2z3Hq!%U}$zi2{3Hq!%V:${!#ia/!#9x,6y!s5,!#>RdQ=WQ!}v1O!}v1!#<Pu2O6!#Ln%A!'>n$!#N8%AO1f>!+VG+|3Hnx!s3$|!$f811!+8w4}2Hc!s2$}!sRC!s+$L!sLC!%&u5!#Yx2S=`!sH$:!s;,!#9t%4O!#]X86!~a%a!#ZQ+O2S=b!#Px24O!#]X,4O1Q=a!#]X>4!s],O2S=cO1S=!'PT%=d!tH/O!#[2@!sO$7!#`#37!uM+5!uM-:r!#[0+O2S=e!u;35!u;/5O1Q:r!u;?5!s],O2S=fO1S=g!u;&g!tj-!u7&S=hO2Q!#Zx8!sR$9!u>$<=Q79!#U|:9!#U|6!#~%%S=!+|1%=i!#\5&=j!$1_/!$SE2s!s/'!&v`1YQ!&'C%=kO3!$TH$=l!$PY3!%eZN!#5k>!&s5%8!#8Jf!sr&!#9>K!$8-;7;!sd-!$<D95O6S=m!$7_Q!$6}%S=n!wa0;3Q:\!xd1!#7n$of4O2f6!#7e1!#@]0!'=B%!s+$RS=pf0Q8\!#5t+<!#5t&!z/%!#~}+<O1f<f2!#mn$!,A7$<!#Xx%K!#3yL!$t,'1!$t,-i2~3Hn!sM%~i303Hu!s3$30!sz+0!#5o9313Hd!sS%1!sSC!%9A6!$d`+l!#5J$!#fN$!|`1!#tz+Q!&\M'jO1Q5a!#3s0!#t&+!#um/!#Jh%!sl,!#3/,5_!sO,!#4''!sn,!&a[4`!$131!%0d&!&a%%!+BW&nO!$tX&l!&a[Am!uv-2!uS0!sg&!uF$!uC,!&a[8k!&a[$jO2S=r!&a[+lO!%KK&!%s#$=s!&a[0!tK-!ul-!tF&!s`/!$1D'=sQ9^!$1D$=r!&al2l!wt1O!$1D1!s<$!,lh7!y,3!$}L+m!#{d>k!y&1kO1Q5b!y&7k!y&/k!y&2k!y&3`!xI/!y&0kO!+-ZA!%3g$=t!y<3l!y</2!$}i&o!w3+m!y<B!&hK,!y<+!ue%!sg&k!y<+k!y<=l!y<%kO2S=u!y<,m!y<+!$+X$=v!y<1!&ip-!u~,!tF&!s`/!y<,v!v4&!wU&2NQ=u!yD3m!x61!yD4k!yD9S=wQ!#}D8!vr'!yG=n!yG1!}\$!%2D,!#}b$=x!t5%y!y\3n!y\/nO1Q:j!yM-<`!s@,!yM2n!yM7<b!y;3o!y;0!$xU%2!%%''20!$=^A1!u=/!uY-=x!ws&n!y;+n!y;=o!y;%nO2S=z!$=^+0!y;+!{J&{!$=^0!tK-!$%`-!tF%!s`/!y;,{!#Xq&x!y;+z!$=w20!x&1!y;4n!y;9!xo;o!xo1o!xo2!$&g$=|O!#3J5o!xl/o!#3J1!/-4&!x{+b!xB/!x{0o!#3JA!%?#$S=}!$Cm20!y50!-Kb%!$%'$!y5$1!y5B2!u[/!uw-=|!wm&o!y5+o!y5<20!y5%oO2S=~!y5,1!y5+!+dx$>0!y51!tK-!$/'-!tF%!s`/!y5+>!#sM&!wU&2NQ=~!y531!xH1!y54o!y57S>1Q!$/0$!y85!v<&!y8'!$/G$!y8-!%CD'!y52!}]$!#Ir'2!y51!%DB&O3S>2!x`6!#Mq$>3!sd,O2S>4!yM/!sy$!#3J4h!y;33!y;0!#E,&6!y;+4!y;B5!ta/!u4,!uz0!t}&5!sy&2!yM'!sO'!yM73!$J<$!wD$6!yM,4!yM'!uk'7!yM1!t]-!u~-!tF&!s`18!yP,!v|'>5!yP'>6!yP34!x`+2!yP7!s<$!,0O5!xc13!xc/3!xc2!yA'!~r$!$2g%7!s_-!x<4=a!x<34!x<08!u1&7!uy+5!x<B!$A}%!#Sa%!te+!x<0!#Rq$>9!sy&3!x<+3!x<=4!x<%3O2S>:!x<,5!x<+!$4]$>;!x<1!t]-!u~-<j!x$,!#cZ&>9!x$+:!x$35!x$+3!x$83!x$5S><Q<m!$:Z15!x'/5!x'25!}h,=!we&:u!sR&!#Y^$>>!x@06!#7}B!%K@$>?!xR37!xR0!$Rm-!wW%8!xRB!%>D%!$R_$!u4&6O1Q:y!sg&6!x@+6!x@=7!x@%6O2S>@!x@,8!x@+!uk&A!x@1!tK-!u~-!tF&!s`/!xQ,A!v4&:y!xQ+@!xQ38O!$660!xQ36!xQ5!w8&>?!vu/!wh07!#6@79!wV38!wV0!$[o&;!uM+9!wVB:!x^/!u<&7O1Q:z!sg&7!wV+7!wV=8!wV%7O2S>!$YD,9!wV+!%Rm$>!$YD1!tK-!ul-!tF&!s`/!wV,CQ:{!wN&!$YU39!wN+7!wN87!wN3S>D!{a'!sO'N!vv,!#^N4!w3&S>E!wK$Q>E!$5L,7Q<A!sc&9!x<4:!x<&S>F!}%<=O!-Ka4!$:?&!wt&!%>I%2>!vE+<!xNB!$_F,!xN+:!#6R1!sB$S>G!sy&:!x`+:!x`=;!x`%:O2S>H!x`,<!x`+!$dT$>I!x`1!$`}-!v8,!tF&!s`/!x`,I!#6c&G!}8+H!xh3<!wi+:!xh8:!xh3!wc0;!#5cB>!w`7<!w`0!%AZ%!$;7$!uE$=!w`B>!xe/!u4&;!w`2!sB$S>!-GE%!sE$!y,+!w`;<!w`%;O2S>K!w`,=!w`+!$eo$>L!w`1!t]-!v5-!tF&!s`/!w`,L!w`'!-GE'>K!w`3=!w`+;!w`8;!w`1S>M!}H;<!}H7!zy&NO2S>!-CX%>O!}K0!uB%=!xQCA!xQ7?!xQ0C!sQ&B!v6+@!xQBA!sX&@!xQ->!xQ2!-rq$>P!sy&>!xQ+>!xQ=?!xQ%>O2S>Q!xQ,@!xQ+!zo$S>R!xQ1!t]-!v5&!#3N+>!s`/!xQ,R!xQ'P!xQ+Q!xQ3@!wT+>!xQ8>!xQ1!$Ak/!s^%!w-$S>S!wa-!xl3!0b`%S>T!xT&T!$Cc06R!sr,!#wm-!s;%@!w;2!$A/$>U!w\+@!0`o$!#hx$S>!,xT%1;Q>SO2!$3z+B!$3z1B!$3z%BQ!$3z'@O!$3z2>WO!$3z&XQ>WO3S>XeQ>X!$3z/!-p~$!$3z1!-mU%!$3z3!0V4%!#k{-!$3z5D!$&nA!$CN/1!&^,0!#|M%!%og0!$5o%1!%og2!$CC3!&^<72F!&^<L!$6T$S>Y!$5]P<!u%/==!tz+!$BP/!tk3=S!vDAT!$4~=M!vD1!s;%N!vD-!$Aq/!$/]8P!wmCV!tO2!$$33PO!$$3/P!#3'$BO!$$3-!$p#%i32!'I4%9pB2132i33!s7%20!s7$3i34!s7&1!s7$4i35!s7&2!s7$5i36!s7&!t/$36i37!s7&4!s7$7i38!s7&5!s7$8i39!s7&6!s7$9i3:!s7&7!s7$:i3;!s7&8!s7$;pB!$4M;!$OO&>ZQ1!/yz'3!zt&Q!1+O2!s>+6O3S>!+eE$8!s;+9!{S+S>!,K5%!$j}&!~L$!$Ot,OO2S>]O!$lu$!,nB'!s+';l!$gv1>^O2p!#C:$!tX-D!tp'!%ic%!s;$EO!$QD$!$lY%!&oJ$!tR%D!tR1QO2S>_O2S>`!%~J'0126fKQ15!+k8$!$mF'5!sl,C!sl1PO2S>!#t=$9P!%mw&g02M]S>bQ2Qg02N:S>cQ>`O2S>dQ9PO2!$tM'f0!tG,sS>ef0Q>dg02O^S>fQ>dO1!tU+!sa%!&R~39t!s=&7!&bm%>g!{H%S>hQ17!&c;$!sR'v!sR$S>i!|P&>iQ17!+8x$S>j!s;%g02P=!&R~C!&%A&>k!t_&>h!|a$!&%A&>lf0Q>c!vU,F!vU1SO2S>mO2S>nf1!$Wb$>nQ>c!%a,02I!#8c%I!#8c+G!#8c4o!#8c'_Q>oO3S>peQ>p!#8c/H!#8c6I!#8c9J!#8cGK!$E_M!$<S$>q!#8u=J!#8u6K!#8u9L!#8uGM!#8uM!$Ep$>r!#8uO!$FY-!+Hp&!$V17!+az$>s!#432!sI-!%J%$>t!uN@!sW/!,^'$>u!uYF>uO2S>v!#9u=!+pe1!s;%U!wD4!s>%!+pbB!sL%W!$BcM!',h$>w!tp21!$Gu7!$1Ba!$@d%!,x+%>xQ!-O/'>^O2S>y!%B&&>!%C;+>z!+UoP7Q2N!#4&$S>{!s~&|!s=&1f2O2!s:&}!ue-!+U}+!#3/,bO2S>~!#3K%U!#E1-pB!%,{03!#<B$!#<7$!#<+$!#;y$!#;n$!#;c$!#;X$!#=G$:p!#;d,!s+$x!s+$M!s2-xi3<3HtLpB013<!$-G$4!#9|46!#4q$!#;S$D!#;S'!#4R%!sY3E!sY4E!sY+!0sp'>`!vA$!#cA'!sa%F!sa'!#;:-G!#;:3>n!#:q0MQ16!#:q16!#7B+E!#7B0RO2S?0O2S?1!#:t&>kQ>lf0g02P]S?2!sa,G!sa1TO2S?3O2S?4!#7}&?4Q?2!#7}1J!#7}%J!#7}+H!#7}3?5!#7}'`Q?5O3S?6eQ?!+gb/!#7h%!#7}1J!}m->q!#7nCL!#7nM!#6v2!#7k2KO!#7k5L!t^/r!#7\CN!#7\MN!t^7!#7Y?>s!to/>t!th,v!#6vI!+X]$?7!tsF?7O!$Wj>U!#6s6!-FK-!#5g/!#6d8X!#6dMX!vL6!#6aw!#6S-1!%/_1EQ8Z!#F\/?8O2!#6q&?9!#6q]>{Q?8O2S?:Q!#6WDcO2S?;!}}&V!#6W~!#6W2i3=3HtDpB013=!#6Q$!#5^&!/9~'!#Ql$Q!+]r$?1Q>^!#3I1G!#3I%G!#3I+E!#3I4<!#3I']Q?<O3S?=eQ?=!%R82!$GZ:=k!+=|8S?>!%p41!+k;$3!'hIa!-:7%!te%!-<C%2S??!$Fh`=m!tDA??!%k7/!$Z8f!%_P,!$H-':!%XLW!$Gq&?@!w{39aQ1Bf4Q17f3f!#<V$>jf7!#35-!{j5!s+$!%Qr$!$Gq&?A!$Gq+;f_O2S?Bf!,#n%2IO!%Gw&IO1fYf^f2O!u,%!|5%oO2i3>5Hca!-9,$3>!$GT$!#MM'!$GT,!u@$M!sF=Q!#S7-A!#<G0NO2S?C!#Am%!#>;%>]!~V&!#QR-f0!sK&!#>8%!#aT%fOO2S?DQ6yfO!#XD,fP!#`Z/!#\k%fPfN!~k'!#c}$!#Tx1?D!tX'6RfP!sv/Q!sv0!$l?%fQfO!sv,!#Gv-fP!}^%E!#<3/D!#<36!$mK->Y!#<3CG!#<3M!/=x$?F!#:H6fSO2S?G!t\+fT!u82U!#J$2S?H!t^/fV!tV3S?I!tY5fV!#:82S?J!#;s/!$f{$?K!#;v2!#P14!s>%!$n]$?L!tl3M!#<35!#P75S?N!#<6;!#P:$?!+|41S?!&Z''!#6W96;Q4v!&'/9!$W=%!}6$Q!s:'|Q=l!#6~5!&$3951!,]=76=f3!%}w-!$i;f!uT$55O2S?R!$Wzf!#NR$??Q?RO3Q3~Q!#ND'!#73`!t|-3PO2S?S!s}m!#824!srW?S!#9t/!sra?Q57Q>x!$lpl!sr,!#CvB4<Q!$lW1!%l^`S?!+g,,!s%&:Q1;f4O2S?U!#7:$f!,\E$>!$lw%1;!s5$!sD$f7!-KN$2Q10f!sR$5f!/d=7N!,[h%?!#q`%?V!$md8!s+;!%g>=S?W!#9w'XO2S?XQ?O!#9>%KO!$660!#4u$!#tP$KO1f7f8f:f;fAfEO;!#<`,!$lKAi3?3Hq!#E|$?i3@4Hc!-|E$3@!s+,2!+#9${!#{K4!#v=$?YQ6y!s8,Q>VO2!$ln'3A4Hu1!s4$3A!$loC3B4Hn!-QO$3B!sTEC3Hue!sS$C!sSED3Hcb!sS$D!sSEE3Hd!tU%E!$a#H0!$a#5!yR2<Q!yI%<Q!$h[&?Zg02RBS?[f!/jj&lO1Q<Y!#CA+!#Gb,!#M|D;}!#FsY5D!$f]046!$f@PS?\!#ED,BQ1PQ!'I9$J!/:2$!$-y'=o!,&6&=oQ17f2!%so$?]!|O4!$fH1S?^!#t$,!$W/$!#t$'1mO1f8f6p+01_!+|d&Q1!-2Lx84Q45!-1PDS?!&nv$QQ!'Qx$7@!#>>/;S?!&n~+m!$Ui$_O!-1D%f0O6i3F4Hnx'!}>$F!&]o$0!,1+&@Q1AQ<Uf!'5c-?aeQ?a!%^J%n0112s01!'-n$f0O!$z,$!#Ph$si3G4Hcb!t&%Gi3H6Hcurr!s6%Hi3I5!s5,IQ9}!&_=,!%f+$:F!'/iE!'7=29PO1Q:FQ!'0\[!uK:!'PI$s!s+$q!tu02!'oz,!'O>4\O!%dh&!+s]$?b!%e_%!+s<$?!&y5&!'c>$1S?d!#t:%!&``,^!$+Y$3@!sw'!#5z,!&V]1!t=0Q!%f#'\!tR/!#T@,3S?eQ!''l1!s_$!''l+!tK$!s?'!'9M1?f!&RK%^!t;$f4Q?fO2S?g!tp/?gO2O6S?h!#4<$i!&aAB!vF&!'P,/!%kF'\!t\/!sw%!+1E-\!$/{,!vH%|!wN/!s_/Q?!+1E&^!s<%2O5S?l!%k='?b!#Wm'!v1%!vS'S?mf4!t41?jO2S?nQ?hQ?fQ?cQ?iQ?jQ?eQ8{Q?lQ?cQ8|Q?h!vq-?nO3!'9M7?o!tO,!t8%!t5+!v>+!wp-!yT+!y5-!tI%?lO;O1S?p!{oYq!#z@&sQ9PO3f<!~r,9r!~r1qeQ?q!'xq39PQ!{3$?oQ!tR\!}C:q!#3h&J4HL1!}Q$3Ji3K2!'^K$3K!tZ&9O!#3HS!}}$9PO2Q9GQ!'r&[!u-:n!#3K&012m!#lg&}!#l>$!{F%T!#mN$9SQ6!#D~$!s<$UO!+<p/!#_\%!sB+!#E&'!s:/3S?reQ?rQ6VQ6WQ6XQ!,duBf7!#U9,f8O2S?s!#S^/9O!#v`=f:!#U3Df:O!#hJ9JQ1H!&2z%!#zK0!sY%!#z@4f;!#>-$!t];!sL&<O2S?t!#j5Ft!ti4!,A7<!&6QJ!#SV2z!%+#2?QO3S?u!&Zs/?v!s^37w!s/'!&]S,!sp&{!#d=%O!&X|:!+{|+yO!+{|&!&\>+z!tQ$!sc<!tH>?uQ4u!tH1!+|aF!&Tr&!+{Z22!#Up+7!&V9N!+|V0!s20!+|i63Q!+|JJ!#Pk?!&N2$!%-nb;o!-4N$!sdB!&Knr;rQ6>!&KA_!-3i+?w!sm<!tK:t!+zl$8:O!+x^u!&Ji_!uL+Q!+zK$!sq;?wQ!+xd%!x#C!&GHZ!#XTE!#^,%<!#tV'Q8=!t`F!&Gl+84O!&FCs!s+$!&F#G!&EnN2Q10f3!&1=$BQ8Ff8!#;7'8Q5M!$@^$!+sp05O3Q!+sP/!+sC06!+sC66!+sC'!+s1$8FfC!sH&!%8&+!08l$f!1X/&Q?s!#Z1I!#Q+<!+rvh!-7,%!&}p&!,_l$!u4$!-6Q%2Q!%Af&!&yz$!'C|&!-1U%!%Af76IO1S?!2#;%?x!t&,O!$[q/6M!t08!%o#$!&uv'!s]+Q6JQ6KQ6NQ17!-/D+g!s^%2O1S?y!#S}$?!#[7%1!-2u/!sw/!&yf,!#A0$e!+l_%IfJfN!-2{/!%J0$!'3g}Q71f0!#C,/73Q!'yZ,!$8^$?zQ75!s:1!sP+!+B:/Q75!s72!#D='WO!+MA1!#X3%!s9/!|u$1f0O1Q75!sC1!#}Y%!sr%X!sr+!+8[$7C!,TX%Yf3!#Eb$1:!#Lt%!+><%!0R[$Z!'z{%2!#u,'NQ1;f{f3!#Et/X!#Et,3!s:-3!#sd-!+o43Z!t^,!#D#$!-SE/!#sd71!+o4B6!/F03!#G2?:!#G2-;!#EX0f<!#EP>f=!#G/E=O2S?{!#G27?t!v&/<8!#F|7>O2S?|!#G#E?O2S?}!#G#F}O2S?~!ta28RQ8SQ8TQ8UQ8VQ8WQ8XQ8!#aq,!$0tT!,_`-!sH:!,`{+!,_6,?f0f2Q4BQ4C!+hz%!%I$B!ts+75!'PO%1Bf3Q?]O2Q!,_#I!#8E%CO2fC!|6&jO1f@fj!,^v~!s+$!%Wc$!}4+X!}4/Y!#cg$;O2!#Ot1Y!|~-4!s:-3S@0eQ@0Q6fQ6hQ6iQ!,yUB!{[$!{h+!#~c+?{!{a>>!{aF>O!#Oj8!{P$!{^+?!,zm+!zS0!{L9@O2S@!$#DF@!$8|4!+4>9!{I=!#KT:6s!#{2/!s2=!#Lh8!s6,3r!#Kie!#yX%RO2S@2Q4<!$JB&!uL%GO2S@3Q48!%e25!t;V@3Q3~Q@2!sr37;O!,j,Z:f1!&-H$!{L&>gf4!}iD8\!+8x,!|9%jfDO2f@fc!}g~!}g&i3L5HwinUpB213LO2i3M3HgxpB013!$3++!+tu9O!%82$RQ?zO2S@4eQ@4!+/z+!$AJ$!#[x$!+9@3Y!+9@?[!+9@PZ!&R\%@!'~s&!#eg$@!%+1%!+Nu&!#hu4!#eS%!#bf$Z!#hu?!t2$!#hm+Z!-Y@$!#he,@7!#he2Z!#he0!#d4+Z!#he3@8!#7Q%!#iz$f5Q@8O2S@9!t`/@9O2O6S@:O2O2S@;!#heB!%_@$@<!#he0f5!tT,!so%=!#h],Z!#h]-Z!#h]-Z!u5/!{F$@=!#G/%!w'&2O5S@>!#h]'@5Q9Y!+8a-ZO1Q@<O2S@?Q@:Q@8Q@6Q@;Q@<Q@7Q8{Q@>Q@6Q8|Q@:!vR-@!'J::!t52!t2+!ut+!wN-!xw+!x[-!tF%@>O;S@@!+']T!}y$!+8Z5Z!&Zg%@A!+8:$9xQ!+6g,\!+6g4\!+6g8[!&WA$!{9&!+@1$!u=%[O!|f4!#qy3f7!sa+^!sa-!|$$!+6W?^!#PB$S@B!+8%-S@!0]r&^O!+6OLa!|n/_!|n@_O1f:!|n,_!2eJ$!|n/!+`63_!|n1!+$K+_!|n5E!|n&a!{j%:Q@EO2S@!'M?/@F!|n%G!{}%H!|nC!+E~$@I!|n2:!tT,!so%J!|n-_!|n/_!|n/_!u5/!|n%J!|n&a!s<%!|n$K!&^d4!vY$O2S@L!#r^+!1sV-2S@M!+6/-_O1Q@IO2S@NQ@GQ@EQ8oQ@L!+<u-S@OQ@HQ@IQ@D!}P$KQ@O!}P$G!w4-@!+bL@@LQ!tG%!tD+!vV+!x0-!yl%_!}P+!tl%Q@DQ@KO;S@P!}PZ!+5~;]!,NA$!+K3-!tS&!+H1$@Q!&^i$>Q1!#sE&@P!#sE/@ReQ@R!+5vG`!{h/^!{h@!}/$!{h,^!#ZX$!{h/S!{h3^!{h1`!vw+^!{h5T!{h&`!zd%9Q@TO2S@U!{h0U!{h%!&aj$@W!{hC!#~P$@X!{h29!tT,!so%Y!{h-^!{h/^!{h/^!u5/!{h%Y!{h&`!s<%!{h$Z!#9X+!%',+1^!{W1[!+5^-^O1Q@XO2S@\Q@VQ@TQ@CQ@WQ@XQ@S!{E$ZQ@C!{E$V!vi-@\!#{79@]!tO,!t8%!t5+!v6+!wh-!#66'!xu-!tI%@ZO;O1S@^!$+$Y!{G&@QQ!+5^9!y7&!&N,-!to+!u_+!sE0[!s]:!u:+!#^c&9!sg-!#_B/!tN4!t62:!s8,!,Vw&17Q3l!tJ,!sn0!tG,`!y>-3lO!'~4=^!#:J-O1S@!-TH%@_!u'7!#Q5&!#50-EO3fG!uD3_!vl:_!u\+a!vl7_!vl:_!vl-:!sg-!vl<`!tN:`!tN+b!tN7`!tN:`!tN-;!sg-!tL';5f0Q!+81$!+6=$!+6$$:LQ17!'_E'!+5c-!+3<:g!#5n%0Q!+32'g!+32=@`!+32;!sp+f!s8/!+324!sp$!'oA0!+,<$:QQ!+2u2!0#1$!+2uc!xs7!xD-!#@^$!%?M2!#<\&a!yA,!{c5_!{c/_O1Q@!&-p>1_!s],!{c%!1vs%@b!yz7!y|:!yd2:!s8,!#b9$!tI$6Z!yx,!u,5`!u,/`O1Q6Z!u,?`!s],!u,%c!u,&c!zY5!z[+!+6y0eO1f>O2Q:VO!+1>0fO1Q@`Q!+191!+;n%2S@dQ9PQ:_Q!+-z,!yn%!#]@/!'hx%2Q10f@!s:-3S@eeQ@e!#gG/!'j8$@!-Yd3!-'^-!$K@,!'hu%@!-Yd2@!++e6!-'p6@!++e08L!#[z0S@j!#^{AGO2S@k!#^~+H!tu1fIO!$\Q2@l!#_0/J!tb5m!#_35JO!$\Q2@n!$/z/!t7$S@o!$/}2!0oi%!#h#3K!y$%!ti1p!#_Y5LO2S@!-W_3S@r!#_\6q!tu5s!$^H/!%f6$@t!$^H23!xO->3!tf3u!tf1!sX$5!x=7v!tc0<!-2d2@w!$vH&5O2S@!+,$,>9!vD7!t9&!%^E$@yO2S@z!tj3!/B00:w!tc5|!vH6:wO2S@}!tn3~Q;2Q!+&#07O!%?}/7!$Hl$iO!+&#~!+&#;@d!+&#=h!#9]3!'s'/!#9dE!/0T%R!#3T/O!+&#4!#9sY!+&#E`O1Q@T!%''+!s;$aO!+%|<bO!#Kq,`!#Kq?`O1f;!#Kq+`!#8b$!#Kq,A0!#y#'bO1Q;7Q;8O6SA!#J-$A2!#JwB!#Vr$A3!#Jw1;!#:A+!so%!,DE-!#N%%!#A&+!#Jw'!#M-+!s_&QA!,DE&b!s<%2O5SA5!#Sa4`!'HM%A6!#K0+`O!#K0,!+%C-`O1QA3O2SA7QA1!+%C$A6!+_n-SA8QA2QA3QA0Q8{QA5QA8Q8|QA!#<a,QA!+bf:1!+%CO@D!xc/!#XL0!s?+O2SA!#bC/A9!#q{$0Q!+%93A0!ts-!xK,!+%9,!u[&:!sw0:O2O6O3Q!+%41aO1!'Ia$!s5&!#qg$!yZ/!s|'c!t=+!+1&$!+$|'!+-#$A!#cg/A<O2SA=O!'}J&A<!u4'!su9A<QA=O6SA>!#?U$A>Q7OQA!'KK$!tC,!t>,O!#Fj-!+m+4f=!uJ,b!/@l$!uJ,!sn&!+,t3=!s?,O2SA?!uG0?!wW'!#Ao%J!#HJ0SA@!#xw$!+$i%A@!u1,e!u1+!#Hu,!y;%!+$i1A?!+$i/A?!sk,!0%?+!+Pe,!#AO/!+5L%!yC$>!s:-3SAAeQAA!+$F1!#AQ$ABQ;IO!+$,,!s7+2Q!+$,$!s7&SACQ;IO!+$,,IQAB!sO+ACQABO!+$,6!#7&$;LO!sN$@fQ@hQ@iQ!#A@=@kQ@lQ@mQ@nQ@oQ@pQ@rQ@sQ@tQ@uQ@vQ@wQ@xQ@{Q@|Q@~!$7y7!$80H!$GP&!$Fy'!$G&4;W!$E`?!$G&0SAD!sf4!'x6&!'z['7w!'}b0!sX@!'w|3!t0+!u&/!'wU9!$G/?!#y528!sL0;f!/Ta/8!$GAN8!s_9f8!$GA$8!$GA3!s6%80!t53!'v;~!'v;9;m!%FI$AEQ4<Q!'v,PLQ!'u}%AF!'u}J>!t#A!so%AE!$sR+7!$C`vAEQ!'u}RAF!uS,!#~?^!%4U$!'g2+!uTY!'yeCmQ!'u}O!$MO=8:!$MOf!'o1s!'mh;;!$M?;;y!s@;!&Wf9CO6Q!'ml^DO6!$L+~!tE;EO6Q;{!tF-!'jk8!$KLit!s+$!$KRHB012vi3N4__p9pB013Ni3O5__p10!s5$Oi3P!s5$1!s5$Pi3Q!s5$!$wc$Q!#;@_!'k7-3f1O2SAGQ!'k-,7!'k-,8!s:+AGO!'k-14!'k-0!-BP%:f!/]<'<Q1!3jt$!s]-!#B4$f:O2!3Ra$!t+$;Q1Jf8f!'d~%!'il,:Q1;O3fAO!#]t+f:f7!#]\%BQ<2fBO2fC!#AK%!sa$fE!'j5-BfHQ17f:!-AE&!tZ'<5!#X7$Q<!sZ$LQ<3!s3'Q!'l[&?!%\53!s+\!$N?N!'in$!'ihMpB113!t$$3!t$$3!t$$3!$?80!#D|$!&4G,!&iy,fPO2Q=hO2SAHQ<rQ<qQ<pQ!'FY$!&9w$!&iy%!%}U&5O!%}U5:uf!%}F1!&k_%!&4I4!%{'%7!%}FA!&?Y,!%xh'5O1Q:w!sg&5O!%}4&5O!%}4;6!%}4$5O2SAI!%}4+7O!%}4&!&?j$AJ!%}40!&@~-!ul,=f!%|{'AJQ@}!%|s$AI!%|s27!#SR&!&=b%!%|s25O!&Cg77!u\0!{]-!tQ-:rO3Q<q!sU&!'fY&7!uZ&O1SAK!#[-$!'gS1!&mV+!xs&!'gS+!&>D%f?QAK!tP-2Y!s0&fP!sj7!'g8,XfYfZf^fwp!$%f&iOOpB2!'g6~!'g6/!s+$!'g0,!'fy'!-$H$!,>b<!'fj>!+]/3!'f[?!'g|3!'fLX!#N]%L!#Yr1A!#Y9%!/h6%SAM!xZ%N!#Yu%f!#Yu-f!#Yu-f!#Yu'!sb+OQAM!#Yx%h!s?%2SAPO5SAQ!#Y{4fO1fAO2SARQ;M!'f<-fO1QALO2SAS!'da'h!'f<$AR!#Yn%!#jv$AT!v8,fO1Q<SO2QAL!#Th+!t2$!#Th+f!#8A$!#Th,8{QAQQAT!'eu-hO1QASO3SAUO3O;SAV!#ZQV!'en8f!x;/dO1Q!'e_%A!'e_%EQ1!'e_&!wI0!vy%AP!'e_<A!'e_'Q<X!uK&AUfF!#~}5!#p0%3!~d2!xM%FO3Q:NO2O2!s]8!v@'!#;r'17!z#7!#3y'!s{%o!sv1!t=,!xc0!#pG-!yj&!t5%!+~-%7!s_-!#8u37m!#8u1!$`6&!#8C$1!,P]&!&lz+h!#8u@!0_r-!#8u&!uD&!|&/!u4,!&bX8g!&\I$!{q$X!&hm+h!#8u&!u`%SAY!#8u/!0a?/!ul,:X!#8u+YQ6p!#8u%X!&hT2h!wT1!#8u2!s<$!&nr<!&6V41!'mY0!#uK-O2SAZ!w?$QAZ!&<A&K!yR3g!z1:gO1Q7mO!'fa0!sS'!zC7h!so:hO1Q9]!so2!sS'O2Q?Zf0Q<\Q!'j:%!s`-lO1Q=t!s`2l!t5/!v-6m!v-7!+}w%SA!1/R%A[!%?a&A\f0Q<aQ<c!'gP50O!$+-7!s>%9p!&ZU&!sE-[!s]:\!s>'!$+-&K!sg-!xR1!tN3!t62:!s8,fK!y,+=}!tJ,O2SA]!tJ8!'-?&0O1Q=}!#~[=2!s]-O2SA^O1SA!$1J%A_!u17!z_<21!wW6!,$d'A!/j#%A`!wW+afY!u~31!wN:1!v>+3!wN71!wN:1!wN-L!sg-!wN<2!tN:2!tN+4!tN'<g!t<32!t<-M!sU-!vUB3!vU7!tt&SA!0<W%Ab!vU+cf0Q!'jE$!'hN$!'h9$<rQ!%`>$!tE$!'gt2!uA-6!uA+8!vi76!vi:6!uS-Q!sg-!uQ@7!uQ7!tj&SA!'rd%Ad!&I|+!'hI%v!s+$wQ17f!,<#%!'f}1!u#-:!u#::!u#-!,:]%2!47r1!t}3;!t}7!tG&SAe!t}&e!t}-y!tw$zQ17f!2'{%!&KP+!'dB@?YO2SAf!sz&f!&GI0!'d--@O1Q!'cF7!&Kq$=1Q!'bf-@O!'bf,2Ip!&Ia&!v9%fY!s:-3SAgeSAhQAg!$-?A^O2SAiQ3_Q?B!$-8/`O!$+M2Aj!$-8/!,wQ3SAk!$-85aO2SA!1Zo1SAm!$-;/!t:$SAn!$-;2!sb$!&?d3!sA$bO2SAp!tr5q!$-A5cO2SAr!t}5!0I_6ArO2SAt!t~3u!$-D/!'cL$Av!$-D2!&#d-=!-%O1SAw!$-D5!&#g5SAx!tf0?!$3[2AyQ!'_cg!y5AAiQAjQAkQAmQAnQAqQAsQAuQAvQAwQAxQAyQ=KQ!']f8!&%,%!s2'!zU%!']ft=!|>11jO2Q=OQ!']6-!&P:+!|+%@!|@-[!s:-3SAzeQAz!|=B!1C[-f!1CH1!zR%!$o]>c!$o]EcO!$o]8Ap!$o]-Ar!{|8dO2SA|O2SA}!tU=!sR&eO2SA~!$orEA~!ta:!w$%!&-v1!xo0!$qN$O!tZ?!sU$!&-vB!'ju/1!&N<6NO!$5=/N!z3%!,~4loO2Q>Z!'Z&;E!u{7F!u{-!#8+-!'b92!v29H!&-\M!2<5$B!,><1Q=]Q=_f0QB0!'TsF!s+$y!s+$!%dS5!|w/!'T^'@O1!#3Mf!x;3L!x;1!#3Hu2!'T^'>!'T^/>!'T^-!s+$|!'T'G!'TQ}!#GF6:!s8,fL!#A''<f!#GZ+O2Q!#GW6!#J[&1O1Q<!,cL>21!s],O2O1SB!#Vu%B!t\/!#JX2!#H=2!sO$4!u,44O1f!0hR%>4!tv32!tv/2O1Q>3!tv9>8O1SB2!te&2!t<-!tc,Acf0Q=`QAHQ79Q<tQ=nQ!'Lo39O!'Lo/!'Sx/!'Lo&k!'Lor!sF$~p!'LaGp!'LZ[!,58+i!#\C>!$M6%7!s5,Q6qO!#\C5gO!#W\1!#\C-!%<h&!wr'7m!sO,!zc+!sn,!#\R39]!#\R2!,8&%!#[x%!/,5-!#[i$i!#\RA!0NO,!#\R'!uS%!sg&!uF$!uC,!#\R8h!#\R$gO2SB3!#\R+iO!#\R&!,94$B4!#\R0!0Ot-!ul,!tF&!s`/!#\c'B4Q6r!#\c$B3!#\c2i!wt1O!#\c2g!#\c?!y&-!$G|+j!y&?h!y&1hO1Q7p!y&7h!y&/hO1Q@!,dv-9]!x:/!xs0h!xs78G!xs3i!xs0!'PM-!vj%j!xsB!#by,!xs+!uD%!#c0&!xs+h!xs=i!xs%hO2SB5!xs,j!xs+!#jR$B6!xs1!#dF-!ul,!tF&!s`/!xs,6Q7q!xs&5!xs3j!we1!xs4h!xs9!#`-$=qQ=w!x];l!x]1lO1Q5c!x]7l!x]/l!~a2l!~a2=t!sO,!xl2lO!'R6AoO!2OK5m!x{/!'Iw/!vr%n!x{B!'X{,!x{+!ub%!sg&l!x{+l!x{=m!x{%lO2SB7!x{,n!x{+!1,$$B8!x{1!'ZH-!u{,!tF&!s`/!x{,8Q5d!x{&7!x{3n!x'1!x{4l!#zL7A\f0Q=yQ>1!xH2!#b=$!#Y#&0!xH1!'J$&!xH%!#by%7!s_-!'5<4f!$#?21!x&0!'BE-!#?Y$2!$#?A!'QT,!$#?'!tu$!$Yb,!$[g$B!'?@&0!x<'!sO'!$#Q61!$#Q$0O2SB!'?@,2!x<'!#do%B!'?@1!'S3-!u~,A^!x',!#Hs&B!'?@'B!'?@32!x3'!w$&!$#Y20!x35QAaf0Q>2Q><Q1BQ!'p|%!wS'4!$'l7r!wS35!wS0!'<B-!vX%6!wSB!'I],!wS+4O1Q@!'>A&4!wA+4!wA=5!wA%4O2SB<!wA,6!wA+!'In$B=!wA1!'K&-!ul,=c!wA,=Q@z!w9&<!w936!w9+4!w984O!'3n8!sL+N!vb,!#b34!vw&SB>!w7$QB>!#b3+>>Q!':K$<@Q<DQ=jf0Q>FQ>M!'&m5!'/{$B?Q1!'&m;=!'&m%B@!t9&@!'&m9<!'&m6=!|I2!#cd&!sD+!'&j,BAO!#R$&B?!'&j-?!#YV1!4of%2Q10fX!s:-3SBBeQBB!$ku-!#cE%!$kr0!tU%!#S</!s>%!2{W%!#S<;!sL%A!&I3MA!sx21!%T\C_!#[E-!0Z]+!#cf/!#[;2!0ZT@A!%TK8Ao!#[4/!-^=+!#by/!uy3A|!t:A!$gV1Q?KQ?MQ?NQ?P!#T34MO!#T3/M!'4c+!#T3+!&[1kO!#Xv6!+R1'!&iz0@O!'#E8!s>$!&j:/!+QD+!4nF'!&QE,?O1Q>]!&RR&!'HF$!su-AO!&~b5BO!&~b;AO1Q>_O2SBC!&~SN@O1Q!&~D3Q>bQ2QQ>cQBCO2SBD!%~i$>ef0QBDQ>fQBD!&}w,!sF%!&k2'!&|+/CO1Q>mO2SBE!%@O$7QBE!&{u-!}Z%D!}n-_!s:-3SBFeQBF!}n0E!}n7!#^+-?F!}_DH!}_N!#]u%G!}bPf!}b/g!yw1fh!#3Q>fi!#e~EiO2SBH!#dF8JQ1H!t1%!#o82!s\$I!{T3!sA$jO2SBJ!#59?!sO%kO2SBK!v[FBKO2SBLO!#f:<Q!x71!s;%!2WY4!s>%S!#7#A!sL%T!#c=M!&l}$BM!tp21!$K},!%Xc86s!$]%'!1~E$3O4O4SBN!$\/B>z!$We_6?!$We8>zO8SBO!$PdT!ub0>|!$M_$!37q%2N!0B$%>!-nj'SBP!vH-!$J{5f0fm!v{,Q!&{E'RO1f>fg!$u^%!&{G~!&{G,p!&{@;A!#7Q3A!#7Q'A!#8D8B!sY4!31Z'!'B@&7QBC!&{@&>[!#7^/D!#7^3BE!&{-NBO1Q?0O2SBQ!&zw1Q!&zr-DO1Q?3O2SBR!#6k'R!&zc-!#6W$E!#6k,`!s:-3SBSeQBS!#6k/F!#6k6G!}Z-BG!#6kCI!#6kMI!#ALSg!#6h-!0r++!#5t/!#6a2j!#6aEjO!#s~8BI!v//BJ!t@,L!#6;ClO2SBT!#6;FTO!#uL>R!#686S!w\/M!#6%CU!#6%MU!w\6!#5~>!#5aD!&x~,!#4hc?:Q!#4HEn!uB,Q!&y6'SO1f>fh!#4H~!#4H0!&y1'>\!%z@%BQ!&xs-!}E%B!}Y-]!s:-3SBUeQBUQ?@Q!&r]&!&rS,!4xb$!s0&!&rS8p!&rJn>O1Q!&r;D@!&r;6!&r17>U!&qzA?!&qzM!'R?%!&qz1!&qh1A!#556!'S95Zp!'S9F!sL$D!#5DMD!|f6?GQ?HQ?IQ!&pU1G!~R7HO!#Ad8IO!#AdFJ!$%/B!'SB2?TQ?Wf0Q?XQ=Y!wZ&HO1QB!/|&%2H!&d/\!|H$!sD$!&cx7>N!&ca+<O1QBAO2!#{q-!&cYDp!&cQGp!&cJGp!&cCGp!&c<pAS!xZ%AS!#Y_%Q!&c4,iO1QAZQ?\Q!&`,0j!#SO/1j!&`,+\!&`,'?_Q?!-NA/!sE%!&^A,!wW$!&^97AVf!%]~-BVeQBV!&^9G!sz$G!s+$H!s+$IQ@E!&]v3@]!&QTS!&]v%@]Q!%Xt[!&]vqY!,AP%BW!$]9%!0|j$BX!#k=%!1#:$1SBY!$aM$!%<R-[O!$[\,Y!%<R?!t5$Q!$]h'Y!#IB$!sR%O2O3SBZQ!%aE1YO!%?L$!xj&!1}B+Y!%aE3B[!%2<%[O1Q1Jf4QB[O2SB\!t`/B\O2O6SB]O2O2SB^!%=LB!/Mk$B_!$bX14!tT,!so%`!%=L,Y!#bd,!v0%|!w-,!s_1QB`!$bR%!sS&2O5SBa!$bO'BWQ9Q!&]?-YO1QB_O2SBbQB]QB[QBXQB^QB_QBZQ8{QBaQBXQ8|QB]!vR-Bb!%a-9Bc!t83!t5+!uw+!wQ-!x}+!x^-!tI%BaO;O1SBd!{8Y!&]?&@A!&]?$9!}x,@@!}x1eeQBe!&]?6!z\$BcQ!tR\!&]?@!~b$J!s+$K!tL3!%v$'!1mO1!|z6!/rM/O2SB!/82&!/e@$B!$%3&!0tq$1!}#5V!}#/T!}#@!/sa08aO3SB!/7l3T!|q1V!x_+T!|q5!/7l&V!{m$!t&-BiO2SB!&fm/B!/7t$B!/7t$B!/7tC!v,&!/7t8T!td/!sw%!/7t-T!}%/T!}%/!s_4QB!/7t&V!s<%!}%$o!}%,!/7t,!v9$!#4N&SBp!t[/!t</BmO2SBqQBkQBiQBgQBlQBmQBh!}H$oQBg!}H$k!w%-B!/7|@BfQ!t=1!t:+!vK+!x,-!yH+!y+-!tN%BoO;SB!/8+3SBs!#:US!|r$8~O2Q8dQBrO1QBs!|wYm!|w:!0#C$s!tE38_Q!/cB'Q!#Ja&!0~}&!/b[2!/~M/O2SBt!x=,Q!x=1u!sz-!v~%Q!v~+!1Pp/!v~&Q!v~+Q!$dp6!t>&v!}5,!0$%08^O3SBw!{h,Bv!sk/6SO2SBx!{;-Q!y}/Q!{;/!tl0!{;%x!{;&S!s<%!{;$yO!/z58S!s<&0Q8_!-HV%S!-HV%SQBu!sw$!u-+!wr$!/z-+Bz!#5+-Bt!#4k%!'a&$B{!vI,!#4k8!tI$N!ve9!#4k$Bw!#4O2Q!#4O0S!us/!#4O2|!y4,Q1JQBzQB|O2SB}!#4H/}!#4H$~O2O2SC0!#4H$By!~b,tQBuQBz!wE1BvO2SC1QB~QB|QB{QC0QBvQBw!~D$yQB{!~D$~!tv-C1!~DA!t6+!z=T!tG%!xQ%!}<1!}JT!|~&!3WB$!yV'!s^Fi3R7HlensmxpB213Ri3S8Hfillamb!s8$Si3T5Hinc!&r<$Ti3U9Hhere_!sH'Ui3V4Hbh!#Wo$Vi3W:Hbits_here!s:$Wi3X6HledphpB013Xi3Y6HrootB!s6$Y!#L-&!%\,'!#L-'i3Z6Hphas!'1p$Zi3[4Hcov!s4$[!%]'Bi3\4Hpos!sT$\!t4=!sT']4Hcnt!sT$]!sTC!sL$!%^UCi3^5Hwin!'cl$^!sUE_5Hhuff!sU$_!sUE`4Hlen!sT$`!sT=i3a5Hinv!wi%ai3b7!wE$m!#[u$bi3c5Hc!w''c!uq+0!tE;d6Hupper!sV$d!tuEe5Hwork!sU$e!sUEf5H!1,7&3f!sUEg5!{&$!sU$g!sUEh6Hcode!sV%h!sVEi3Hn!w%%i!sSEj4Hmxz!sT$j!sTEk5Hmxn!sU%k!sUEl3H!wy&l!sSEm5Hmas!w:%m!sUEn5!y%$!sU$n!ya?o5Hctx!ya%oi3p4H!~h$013pi3q6!~{$l!s6$qi3r4!~V$B013ri3s4Hin!}r%si3t4Hct!uE%ti3u4Hco!sP%ui3v4Hty3!s4$vi3w4Hcty!s4$wi3x2s!tu%!,+X$[i3y1c!s7$yi3z2!sO&zo").
Qed.

(** the [it_pre] root clamp only ever RAISES a root that is already
    at least the max — shape-generic, so the caller needs no spelling *)
Lemma clamp_ge : forall mx r0 mn,
  mx <= r0 ->
  mx <= (if (if mx <? r0 then mx else r0) <? mn
         then mn else (if mx <? r0 then mx else r0)).
Proof.
  intros mx r0 mn H.
  destruct (Z.ltb mx r0) eqn:E1.
  - destruct (Z.ltb mx mn) eqn:E2;
      [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia.
  - destruct (Z.ltb r0 mn) eqn:E2;
      [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia.
Qed.

(** existence from a positive count *)
Lemma zcount_pos_ex : forall n i0 lens b,
  0 < zcount n i0 lens b ->
  exists j, i0 <= j < i0 + Z.of_nat n /\ lens j = b.
Proof.
  induction n as [|k IH]; intros i0 lens b H; cbn [zcount] in H; [lia|].
  destruct (Z.eqb_spec (lens i0) b) as [He|Hne].
  - exists i0. split; [lia | exact He].
  - destruct (IH (i0 + 1) lens b ltac:(lia)) as [j [Hj Hl]].
    exists j. split; [lia | exact Hl].
Qed.

(** the break's fix-up write *)
Lemma amb_break_finish : forall ty c cnt0 st st1,
  ty = x_type c ->
  CovCtxOk c cnt0 ->
  CovInv c cnt0 st ->
  LeafShape ty (it_here c st) ->
  (forall j, AmbE (s_tbl st j)) ->
  it_step c st = ItBreak st1 ->
  forall j, AmbE (it_finish st1 j).
Proof.
  intros ty c cnt0 st st1 Hcty Hctx Hinv Hherel Hamb Hstep.
  pose proof Hctx as Hctx2.
  destruct Hctx as (Hroot & Hmask & Hmx & Hmxnz & Hmxz & Hnn & Hcodes & Hlens
                    & Hcnt0 & Hwork & Hupper & Hcase & Hrootmx).
  destruct Hinv as (Hlen & Hhuff & HwinL & HwinU & Hcnt & Hpos & Hcov
                    & Hphase).
  assert (Hbits_here : c_bits (it_here c st) = s_len st - s_drop st).
  { apply bits_here_val.
    destruct Hphase as [(Hd & _) | (Hd & Hrl & _)]; rewrite Hd; lia. }
  assert (Hbh2 : 1 <= c_bits (it_here c st) <= 15).
  { rewrite Hbits_here.
    destruct Hphase as [(Hd & _ & _ & _ & Hlr) | (Hd & Hrl & _)];
      rewrite Hd; lia. }
  pose proof (AmbE_of_leafshape ty _ Hherel Hbh2) as Hhere_amb.
  assert (Hincr : 0 < Z.shiftl 1 (s_len st - s_drop st)).
  { rewrite shiftl1
      by (destruct Hphase as [(Hd & _) | (Hd & Hrl & _)]; rewrite Hd; lia).
    apply pow2_pos_z.
    destruct Hphase as [(Hd & _) | (Hd & Hrl & _)]; rewrite Hd; lia. }
  assert (Hfillamb : forall j, AmbE
            (it_fill (Z.to_nat (Z.shiftl 1 (s_curr st)
                                / Z.shiftl 1 (s_len st - s_drop st)))
               (s_tbl st)
               (s_next st + Z.shiftr (s_huff st) (s_drop st))
               (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st) j))
    by (apply amb_fill; [exact Hincr | exact Hamb | exact Hhere_amb]).
  unfold it_step in Hstep. cbv zeta in Hstep.
  destruct (Z.eqb (zset (s_count st) (s_len st)
                     (s_count st (s_len st) - 1) (s_len st)) 0) eqn:Hhit;
    cbn [andb] in Hstep;
    [| exfalso;
       repeat match type of Hstep with
              | (if ?b then _ else _) = _ => destruct b
              end;
       discriminate Hstep ].
  destruct (Z.eqb (s_len st) (x_max c)) eqn:Hmxeq; cbn [andb] in Hstep;
    [| exfalso;
       repeat match type of Hstep with
              | (if ?b then _ else _) = _ => destruct b
              end;
       discriminate Hstep ].
  injection Hstep as Hst1. subst st1.
  unfold it_finish.
  cbn [s_huff s_next s_len s_drop s_tbl].
  destruct (Z.eqb (it_rev_incr (s_huff st) (s_len st)) 0).
  - exact Hfillamb.
  - intro j. apply amb_tset; [exact Hfillamb|].
    apply AmbE_marker.
    destruct Hphase as [(Hd & _ & _ & _ & Hlr) | (Hd & Hrl & _)];
      rewrite Hd; lia.
Qed.

(** through the loop *)
Lemma amb_loop : forall n ty c cnt0 st r,
  ty = x_type c ->
  (x_type c = CT_LENS \/ x_type c = CT_DISTS \/ x_max c <= x_root c) ->
  0 < x_codes c ->
  (forall st', LeafShape ty (it_here c st')) ->
  CovCtxOk c cnt0 ->
  CovInv c cnt0 st ->
  SubLedger ty c cnt0 st ->
  (forall j, AmbE (s_tbl st j)) ->
  it_loop n c st = Some r ->
  match r with
  | ItBreak st1 => forall j, AmbE (it_finish st1 j)
  | ItOverflow t => forall j, AmbE (t j)
  | ItCont _ => True
  end.
Proof.
  induction n as [|n IH]; intros ty c cnt0 st r Hcty Hty3 Hcod Hhere Hctx
                                 Hinv Hled Hamb Hl;
    cbn [it_loop] in Hl; [discriminate Hl|].
  destruct (it_step c st) as [st'|st'|t'] eqn:Hs.
  - pose proof (amb_step ty c cnt0 st Hcty Hty3 Hcod Hctx Hinv Hled
                  (Hhere st) Hamb) as HA.
    rewrite Hs in HA.
    exact (IH ty c cnt0 st' r Hcty Hty3 Hcod Hhere Hctx
             (cov_step_cont c cnt0 st st' Hctx Hinv Hs)
             (ledger_step_cont ty c cnt0 st st'
                Hcty Hty3 Hctx Hinv Hled (Hhere st) Hs)
             HA Hl).
  - injection Hl as <-.
    exact (amb_break_finish ty c cnt0 st st' Hcty Hctx Hinv (Hhere st)
             Hamb Hs).
  - injection Hl as <-.
    pose proof (amb_step ty c cnt0 st Hcty Hty3 Hcod Hctx Hinv Hled
                  (Hhere st) Hamb) as HA.
    rewrite Hs in HA. exact HA.
Qed.

(** the CODES call's [match] parameter *)
Lemma it_pre_go_codes_match : forall lens codes root0 t0 c st,
  it_pre CT_CODES lens codes root0 t0 = PreGo c st ->
  x_match c = 20.
Proof.
  ltac2:(KReplay.run1z (kr_t_ItGAmb ()) [] "#%KEp%1p%2p%3p%4p%5p'2g001nS10g0000S11Q11g02Seg000NS12g003GS13g004fS14g02U>S15g02V^g02X=S16f5f4f3f2O5g02Y^S17f1f0O2O3g00dRS18g02[>S19g00WYS1:Q!s%Lg00X8O1!s$=S1;O1S1<g02\aS1=g01aNS1>g00hIS1?f5O1g00=oS1@f6g01boS1AO4O3Q1@O2g00cUS1BQ1BQ14Q15!s/$5f0g02^AS1Cg02?HS1DQ1Df5Q1@g02@ag00K1S1Eg00O2S1FQ!s%1g00KOS1G!tn%HO1S1IO1S1J!s7%KO1Q1EQ1GO1Q1@O3S1LO3!s8,LO3O1S1Mg02_aS1NQ11Q!w8$`CS1OQ1<!sQ,!s-'>Q1?f7!su$f8Q1AO4S1PO4S1Q!uE%g02adS1RQ16f0Q19!sk$=!s^&8!s^%9!s^&SO3S1TO3g02cJS1U!sh+9CS1VQ16g01XJS1W!tM,B!yM$0d5S1X!s4%Q1XQ1Tf7O2!s,$n010!s#$2!y~%Yg02djS1Z!xS$<O1S1[!su,TQ1SO4S1\O2Q1\Q1Y!se-101S1]O2S1^O2g02fMS1_Q17g02gmS1`Q16f8f9Q1]Q1Tg00N8S1aQ1^!t+'!s[$iMS1bQ10Q10g02ijS1c!v#/g02kJS1dQ1;!tc,Sg021lS1eQ1A!x+2fO4Q1AO5O3S1g!uv$0Q18!vH$079O2S1hg02ljS1i!sD28YO2S1jg02nHS1kQ1g!vH1!s401!sc'hg02ofS1l!s7'jg031CS1m!sgG1Q1hQ!zy$L4S1n!zp$K!|Z%!sF'jQ1@!uZ$!{6%!sJ%!{4&oO1S1p!s2%q!t;>0S1rO:g025DS1s!sw$@!x<$@!wb$!t-%n!s%~!u#'tO1S1uO1!s$[S1v!yV$\Q1Sf6O;O2!vs1!w%3Ui201xi213lftn1011!v,$211121!wX57f4f3O2S1wO3Q14!|X$32`S1xf5O1Q1qO3S1yi221HpB1122f0!#4W&CQ!#4E$4!vm$!#3J4Q17f3f2O2S1zO3g01a2S1{!sa$M!s+$5p-0f0g021OS1|g01>DS1}Q1|Q1|i231ii241ti251ci262stn0112300040010124!}I$25126i271epB0127g034@S1~Q1wf0O6Q!t%$_lS20Q1yf0O2i282H0pB2128!sY$2!uI'!#5C%Q!#5>>6!}]%7Q1AO4O4!#4N$Q!#534PO3S21O3Q!#4r&Q1VQ16Q!#4h2Q!#4c-21f6O2!s,$!{5222Q1ZQ!#4V,21Q1PO4S23O2Q23Q22!#4V124O2S25O2Q1_Q17Q!#4L$7f8Q24!sd$aQ25!#4G+Q!#4B&Q!#4=$!#7v+!#480PQ!#3x-26!~u+Q!#3f+jQ1kQ26!#3TGQ!#3O,Q1m!s]DrO:Q!~0+23!s+$!zA%vQ25!s8$Pf5!|7F!|'5Q1zO3Q1Q!xw%O1!y#'!y30f0!xa<!y6$:!vV%;!#:n$27O3S28!xuS8f9O2!s,$!xu39!xu38Q27O4S2:O2Q2:Q29!xu3;O2S2<!xu2:f;Q2;Q28!xu$<!xu=!uE,!xu027!xu1=!xu==!xuY=!xuO:!s+$;!xu'<!v$$7f8!xuCS2>!xx:7f6f5O2S2?!#5o&Q1x!{{%qO3S2@!#5e+!y8'2>Q17f7f6O2O3!y5&1!y53;!vn%<!#3E$3O3!ul$!#D+1!yCP!t/2=!t/%>!z>&AO3S2Bf<O2Q2Bf<!ye3C!ye3BQ2!s^$DO2Q2DQ2C!ye3EO2S2FO2S2G!yh0=f>Q2EQ2B!yh$F!yh=!to,!yh1A!yh1H!yh=H!yhYH!yhOD!s+$E!yh'F!v'$Af;!#3_D7f:f9O2S2I!yP/;!yP+J!#<72UQ17f9f8O2S2KO3Q!#;k%U!#;k,Q!#;^&Q1|!#;L=!#;G$S2LQ1~Q2I!#;E%Q20Q2Jf0O2!#;:6!y}Z<!x4%=!y}&MO3S2Nf;O2Q2Nf;!y}3O!y}3NQ2MO4S2PO2Q2PQ2O!y}3QO2S2R!#4d1<f=Q2QQ2N!yz$R!yz=!tl,!yz1M!yz1S!yz=S!yzYS!yzOP!s+$Q!yz'R!v$$Mf:!yz5Q!y/$2G!t;$!#333!v@-?f@!x&E?!v<%@!x&&TO3S2Uf>O2Q2Uf>!x&3V!x&3UQ2TO4S2WO2Q2WQ2V!x&3XQ2UQ1a!yf/2XO2S2Y!wx=!tb,!wx1T!wx1Z!wx=Z!wxYZ!wxOW!s+$X!wx'Y!uv$Tf=O;O2S2[!~i5<f!s@$\!~i/=!~i+]!~i3_Q17f;f:O2S2^!~i,_!~i0!~f%}!~iG!~f$\!~f/]!~f;!yX'>f?!yXE>!wt%?!yX&_O3S2`f=O2Q2`f!#=P1S2a!yX3`Q2_O4S2bO2Q2bQ2a!yX3cQ2`!yX3cO2S2d!yX=!tb,!yX1_!yX1e!yX=e!yXYe!yXOb!s+$c!yX'd!uv$_f<O;O2Q2^O3g034\S2f!w[$3!xg%Q13f0!sk,!vl1!wa2@!u}%A!wa&gO3S2hQ2gO4S2i!sd$!#EE4hf?O2!s,$!x%3jQ2iO2Q2iQ2j!wk3k!u;&!wk/kO2S2l!sV$gf>O;S2m!u-JA!u-%B!u-&nO3S2oQ2nO4S2p!u-:of@O2!s,$!u-3qQ2pO2Q2pQ2q!u-3r!u-6rO2S2s!sV$nf?O;Q2mf0!|m-11112401!|m22[!|m+4!wt$!ua+B!#SQ$59S2t!#<D28!#7-4Q1=O5Q1@O2!sK@!#Xc$tO1O1S2u!sX&S2v!s[Cn!#Y@&!#W<$2w!s,%x!sh+y!tEE!s['z!s[+{!tEFo!s[%|!s[+}!s[CpO1S2~!sV'30!t3FH!t3$31!s[+!vdDIO1S33!sV+4!sVCtO1S35!sV+6!sVB2wO1S37!sV+8!t-CoO1S39!sV+:!sVCHO1S3;!sV+<!vCF!xi%3!y~'S3>!z%F!s[&?!s[+@!s[CGO!wM,A!{q$!s;%!}X1Q3!#3q1Q3!#9,1Q3!#Dt-100Q39!s737!s735!s733!s731!s722~!s73|!s73z!s73x!s73u!s721=!s71S3BO2Q3!#CB$1Q3A!s/&2tQ3?Q!sC2@!sC-=!sC3>!sC-;!sC3<!sC-9!sC3:!sC-7!sC38!sC-5!sC36!sC-3!sC34!sC-1!sC32!sC,2~!sC30!sC-|!sC2!#3+'2tQ2z!sC3{!sC-x!sC3y!sC-u!sC3v!sC,1EQ1uO1S3C!sK2!{@83C!#7E0!sg&JO1S3D!sgHD!sg'3BQ3D!y61!s401Q3C!sE@!z,3!sE3x!sEAz!sEA|!sEA~!u0A1!sEA3!sEA5!sEA7!sEA9!sEA;!sEA=!sEA?!sE@!#5:4!sJ4S3E!#@T83Bf>!y,$!#N9/100S3FQ3EO2Q3EQ3F!st3G!#@T43G!sS%!#KX$f;O3Q!#Dv%2!#Dv&2f0!#I^%AfBQ2rQ2oQ1aQ2s!#7b'!#G~3!#Bw+!#G~0n!#G~/3!#ZN<3!#ZNX3!#ZNDS3I!uD&BfC!vy6!#E91B!u@%C!#E9$3JO3S3KfAO2Q3KfA!t<1S3L!#F-13KQ3JO4S3MO2Q3MQ3L!wY3NQ3K!#K|13NO2!vy=!t_,!vy03J!vy1O!vy=O!vyYO!vyDQ3If1!#G#D!#PE'@fAQ2kQ2h!ye$l!uj=!#Kf+!ye1g!uj1P!uj=P!ujYP!ujE2mO2Q17f=f<O2f1!#IM%2!uY-!yz6!#8B0!#N=,!#IJ<!sK/2uO5S3Q!#Ah%R!sQ@xO5S3S!sQ&T!sQ@zO5S3U!sQ&V!sQ@|O5S3W!sQ&!uG@2~O5S3Y!sQ&Z!sQ?31O5S3[!sQ&\!sQ@3O5S3]!sQ&^!sQ@5O5S3_!sQ&`!sQ@7O5S3a!sQ&b!sQ@9O5S3c!sQ&d!sQ@;O5S3e!sQ&f!sQ@=O5S3g!sQ&h!sQ@?O5S3i!sQ&j!yj@!#H1&S3k!sV&l!#H4~!#H4~!#H4smf?O2Q3mf!#=D1S3n!vr&!#T;,3m!sR$!s?&3l!sH,3?!sC3j!sC-=!sC3h!sC-;!sC3f!sC-9!sC3d!sC-7!sC3b!sC-5!sC3`!sC-3!sC3^!sC-!u^4\!sC,2~!sC3Z!sC-|!sC3X!sC-z!sC3V!sC-x!sC3T!sC-u!sC3R!t|-C!sC2!|<9!#HZ43D!s_H!#HR+m!#HR~!#HR~!#HR~!#HR~!#HR~!#HRMoO2Q3oQ3n!s?3p!yR$!#CB0p!#CB>!yo,e!s%LfQ3?Q3kO3S3qQ3=g00aXS3r!sB/Q3?O4Q3iO2S3sO3S3!#3[$!sJ$!s[$Q3sQ3=O4Q3gO2S3uO3S3vQ39!sJ'!sV%uQ3;O4Q3eO2S3wO3S3xQ37!sJ'!sV%wQ39O4Q3cO2S3yO3S3zQ35!sJ'!sV%yQ37O4Q3aO2S3{O3S3|Q33!sJ'!sV%{Q35O4Q3_O2S3}O3S3~Q31!sJ'!sV%}Q33O4Q3]O2S40O3S41Q2~!sJ'!sV$40Q31O4Q3[O2S42O3S43Q2|!sJ&!sV%42Q2~O4Q3YO2S44O3S45Q2z!sJ'!sV$44Q2|O4Q3WO2S46O3S47Q2x!sJ'!sV$46Q2zO4Q3UO2S48O3S49Q2u!sJ'!sV$48Q2xO4Q3SO2S4:O3Q3C!sG'!sS$4:Q2uO4Q3Q!$'w$!#F8$4;Q!s%%1qO:f=!#rW%2!#N4,!#4P%!#Dr<!#j%,!#Dr<!sK/2uO5S4<!#>N$4=!sQ@xO5S4>!sQ&?!sQ@zO5S4@!sQ&A!sQ@|O5S4B!sQ&C!sQ@~O5S4D!sQ&E!sQ?31O5S4F!sQ&G!sQ@3O5S4H!sQ&I!sQ@5O5S4J!sQ&K!sQ@7O5S4L!sQ&M!sQ@9O5S4N!sQ&O!sQ@;O5S4P!sQ&Q!sQ@=O5S4R!sQ&S!sQ@?O5S4T!sQ&U!yj@!#Dr'4V!sV&W!#Dr~!#Dr~!#Drr4Xf@O2Q4X!#sZ/!s@$Y!vr&!#Dr,4X!sR$!s?&4W!sH,3?!sC3U!sC-=!sC3S!sC-;!sC3Q!sC-9!sC3O!sC-7!sC3M!sC-5!sC3K!sC-3!sC3I!sC-!u^4G!sC,2~!sC3E!sC-|!sC3C!sC-z!sC3!#j5,2x!sC3?!sC-u!sC3=!t|-C!sC2!|<9!#Dr7!s_G!#Dr'4X!#Dr~!#Dr~!#Dr~!#Dr~!#Dr~!#DrL4ZO2Q4ZQ4!$Zw24[!yR$!#Dr/4[!#Dr>!yo,!#DrQ4VO3S4\Q3=Q!#Dm-4V!#Dm$4TO2S4]O3S4^!#Dm+!sV%4]!#Dm$4RO2S4_O3S4`!#Dm+!sV%4_!#Dm$4PO2S4aO3S4b!#Dm+!sV%4a!#Dm$4NO2S4cO3S4d!#Dm+!sV%4c!#Dm$4LO2S4eO3S4f!#Dm+!sV%4e!#Dm$4JO2S4gO3S4h!#Dm+!sV%4g!#Dm$4HO2S4iO3S4j!#Dm+!sV%4i!#Dm$4FO2S4kO3S4l!#Dm,!sV$4k!#Dm$4DO2S4mO3S4n!#Dm,!sV$4m!#Dm$4BO2S4oO3S4p!#Dm,!sV$4o!#Dm$4@O2S4qO3S4r!#Dm,!sV$4q!#Dm$4>O2S4s!#Dm/!sS$4s!#Dm$4<!#Dm/tQ!s%%1qO:f>!#Dm%!$,02Q!$,'<!#i[,!#Dk<!sK/!$+v+4u!sN@!$+\'4v!sN@!$+O'4w!sN@!$+B'4x!sN@!$+:'4y!sN?!$+,+4z!sN@!$'}'4{!sN@!$'u'4|!sN@!$'m'4}!sN@!$'e'4~!sN@!$']'50!sN@!$'P'5!xs@!$'C+5!xv@!#DD'!sS&3!#DA~!#DA~!#DAr54O2Q5!$$w&5!$Sx$!#Ck&!sC2!#?6-=!sC31!sC-;!sC3!$%E,39!sC2!yG+!#Ck$!sC2!$%b,35!sC3|!sC-3!sC3!$&#,31!sC3z!sC,2~!sC3!$&D-|!sC3x!sC-z!sC3w!sC-x!sC3!$&~,2u!sC3u!t|-C!sC2!{`9!#Ck7!s_G!#Ck'54!#Ck~!#Ck~!#Ck~!#Ck~!#Ck~!#CkL55!$'3854fA!y,$!#~n/100S56Q55O2Q55Q56!st37!$'3457!sS%3Jf@O;!#>$${!#[o+CfD!tM6!zr2C!zr%DQ!#>&>!sK/2uO5S58!#80%9!sQ@xO5S5:!sQ&;!sQ@zO5S5!#\m%5=!sQ@|O5S5!#\m%5?!sQ@~O5S5!#\m%5A!sQ?31O5S5!#\m%5C!sQ@3O5S5!#\m%5E!sQ@5O5S5!#\m%5G!sQ@7O5S5!#\m%5I!sQ@9O5S5!#\m%5K!sQ@;O5S5!#\m%5M!sQ@=O5S5!#\m%5O!sQ@?O5S5!#\m%5Q!yj@!#[o'5!#\r%5S!#>T~!#>T~!#>TsTfBO2Q5TfB!s@3!#[0,!~L+T!sR$!s?&5!#[5-?!sC3!#[5-=!sC3!#[5-;!sC3!#[5-9!sC3!#[5-7!sC3!#[5-5!sC3!#[5,33!sC3!#[5,3!u^4!#[5-~!sC3!#[5-|!sC3!#[5-z!sC3!#[5,2x!sC3;!sC-u!sC39!t|-C!sC2!|<9!#?&8!s_F!#?&+T!#?&~!#?&~!#?&~!#?&~!#?&~!#?&MVO2Q5VQ5U!s?3W!yR$!#[o/5W!#[o>!yo,!#[oQ5RO3S5X!#[o25R!#[o$5PO2S5YO3S5Z!#[o+!sV%5Y!#[o$5NO2S5[O3S5\!#[o+!sV%5[!#[o$5LO2S5]O3S5^!#[o+!sV%5]!#[o$5JO2S5_O3S5`!#[o+!sV%5_!#[o$5HO2S5aO3S5b!#[o+!sV%5a!#[o$5FO2S5cO3S5d!#[o+!sV%5c!#[o$5DO2S5eO3S5f!#[o+!sV%5e!#[o$5BO2S5gO3S5h!#[o+!sV%5g!#[o$5@O2S5iO3S5j!#[o+!sV%5i!#[o$5>O2S5kO3S5l!#[o+!sV%5k!#[o$5<O2S5mO3S5n!#[o+!sV%5m!#[o$5:O2S5o!#[o-!sS%5o!#[o$58!#[o-5pQ!s%%1qO:S5qQ12!$m9+0O!$m9$pB0125g01KZ!s@$qO!sK+q!sG$d!sZ+Q5q!s[&ef@f1O6i292_H!sh$9i2:2Hc!s2$:f0O1!$lo$!s0,!$ly$i2;1bn0112;01!$AN$f1!sI&;!sI%!sDA!s+$1!u4%!$zz,5f4!up%!$zw&!$z?%?!$nW-@!$nW2i2<1oi2=1z!%&~$<01!%&~$=00!tG+<!te41!te:!$F0$5i2>2t0!s2$>i2?5roo!s5&?i2@5codes!s5$@i2A4len!s4%Ao").
Qed.

Lemma it_pre_go_codesf : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st ->
  x_codes c = codes.
Proof.
  ltac2:(KReplay.run1z (kr_t_ItGAmb ()) [] "#%Vop%1p%2p%3p%4p%5p%6p'2g0000S10g001nS11Q10Q10g02Seg000NS12g003GS13g004fS14g02U>S15g02V^f6f5f4f3f2O5g02Y^S16f1f0O2O3g00dRS17g02[>S18g00WYS19Q!s%Lg00X8O1!s$=S1:O1S1;g02\aS1<g01aNS1=g00hIS1>f5O1g00=oS1?f6g01boS1@O4O3Q1?O2g00cUS1AQ1AQ14Q15!s/$5f0g02^AS1Bg02?HS1CQ1Cf5Q1?g02@ag00K1S1Dg00O2S1EQ!s%1g00KOS1F!tn%GO1S1HO1S1I!s7%JO1Q1DQ1FO1Q1?O3S1KO3!s8,KO3O1S1Lg02_aS1M!wW$5g02`CS1NQ1;!sQ,!s-'=Q1>f7!su$f8Q1@O4S1OO4S1P!uE%g02adS1Qf:f0Q18!sj$<!s]&8!s]%9!s]&RO3S1SO3g02cJS1T!sg+9CS1Uf:g01XJS1V!tK,A!yE$0d5S1W!s4%Q1WQ1Sf7O2!s,$n010!s#$2!z%%Xg02djS1Y!xQ$;O1S1Z!su,SQ1RO4S1[O2Q1[Q1X!se-101S1\O2S1]O2g02fMS1^Q16g02gmS1_f:f8f9Q1\Q1Sg00N8S1`Q1]!t''!sZ$iMS1aQ11Q11g02ijS1b!u}/g02kJS1cQ1:!tb,Rg021lS1dQ1@!x%2eO4Q1@O5O3S1f!uu$1Q17f:g0079S1gO2S1hg02ljS1i!sF18YS1jO2S1kg02nHS1lQ1f!vK1!s401!se'hg02ofS1m!s7'kg031CS1n!sgG0Q1hQ!zz$L4S1o!zq$J!|['p!sI'kQ1?!ua$!{:%!sM%!{8&qO1S1r!s2%s!t>>0O:g025DS1t!st$?!x?$?!wf$!t'%o!s%~!t|'uO1S1vO1!s$[S1w!yZ$[Q1Rf6O;O2!vs1!w%3Ti201xi213lftn1011!v&$211121!wX56f4f3O2S1xO3Q14!|[%>MS1yf5O1f8O3S1zi221HpB1122f0!#4W&BQ!#4E$4!vl$!#3J4Q16f3f2O2S1{O3g01a2S1|!sa$L!s+$5p-0f0g021OS1}g01>DS1~Q1}Q1}i231ii241ti251ci262stn0112300040010124!}K$25126i271epB0127g034@S20Q1xf0O6Q!t%$_lS21Q1zf0O2i282H0pB2128!sY$2!uI'!#5C%Q!#5>>6!}`%7Q1@O4O4!#4O$Q1Qf9!#53/OO3S22O3Q!#4r&Q1Uf9Q!#4h2Q!#4c-22f6O2!s,$!#4c123Q1YQ!#4V,22Q1OO4S24O2Q24Q23!#4V125O2S26O2Q1^Q16Q1_f9f7f8Q25!sc$`Q26!#4G+Q!#4B&Q!#4=$!#7s+!#480OQ!#3x-27!#3X+9Q1gO2S28Q!#3n-9Q1jO2S29Q1lQ27!#3dE28Q!#3_'29Q1n!s]G0!s]$!#3C&29!zP$!~yBQ!~t+2!{$$25!s5$wQ26!s8$Of5!|{F!|o5Q1{O3Q1P!yd%O1!yl'!yx0f0!yN,<!#;[4:!wE%;!#;[$2:O3S2;!yb2<!ybB;f9O2!s,$!yb3<!yb3;Q2:O4S2=O2Q2=Q2<!yb3>O2S2?!yb/<f:f;Q2>Q2;!yb$?!yb=!uC,!yb02:!yb1@!yL,<!yb&A!yb0<!yb&B!yb$@!ybGA!yb-B!yb$@!ybGA!yb-B!ybR=!s+$>!yb'!s8$2:f8!ybCS2C!ye:6f6f!~'$D!#7H&Q1yf7O1f!y-$E!#7>+!y|'2CQ16f7f6O2O3Q1Qf=f1!yy3;!w\%<!#4u$3O3!ug$!#E\1!z/0?!z/A!t-2=!t-%>!{%&FO3S2Gf<O2Q2Gf<!zQ3H!zQ3GQ2FO4S2IO2Q2IQ2H!zQ3JO2S2KO2S2L!zT,?f=f>Q2JQ2G!zT$K!zT=!tn,!zT1F!zT1M!z>,?!zT&N!zT0?!zT&O!zT$M!zTGN!zT-O!zT$M!zTGN!zT-O!zTRI!s+$J!zT'K!vr$Ff;!#58D6f:f9O2S2P!z</;O1f>O3S2Q!#>T2TQ16f9f8O2S2RO3Q!#>0%T!#>0,Q!#={&Q1}!#=i=!#=d$S2SQ20Q2P!#=b%Q21Q2Qf0O2!#=W6!zj'>!zjP<!xz%=!zj&TO3S2Uf;O2Q2Uf;!zj3V!zj3UQ2TO4S2WO2Q2WQ2V!zj3XO2S2Y!#6=->f<f=Q2XQ2U!zg$Y!zg=!tk,!zg1T!zg1Z!zQ,>!zg&[!zg0>!zg&\!zg$Z!zgG[!zg-\!zg$Z!zgG[!zg-\!zgRW!s+$X!zg'Y!vo$Tf:!zg5Q!yu$2L!t8$!#4f3!w/'Af?f@!xpE?!w'%@!xp&]O3S2^f>O2Q2^f>!xp3_!xp3^Q2]O4S2`O2Q2`Q2_!xp3aQ2^Q1`!zT/2aO2S2b!xg=!tb,!xg1]!xg1c!xQ,A!xg&d!xg0A!xg&e!xg$c!xgGd!xg-e!xg$c!xgGd!xg-e!xgR`!s+$a!xg'b!vf$]f=O;O2S2f!t?36f<f!s@$g!#4E-=O1f@O3S2h!#4E2^Q16f;f:O2S2i!#4E+^!#4E/!#4B$~!#4EFQ20Q2g!#4B-h!#4B:!zF$@f>f?!zFE>!xb%?!zF&jO3S2kf=O2Q2kf=!zF3l!zF3kQ2jO4S2mO2Q2mQ2l!zF3nQ2k!zF3nO2S2o!zF=!tb,!zF1j!zF1p!z0,@!zF&q!zF0@!zF&r!zF$p!zFGq!zF-r!zF$p!zFGq!zF-r!zFRm!s+$n!zF'o!vf$jf<O;O2Q2iO3g034\S2s!xJ$3!yV%Q13f0!sk,!w\1!xQ2@!vm%A!xQ&tO3S2uQ2tO4S2v!sd$!y;42uf?O2!s,$!xq3wQ2vO2Q2vQ2w!x[3x!u;&!x[/xO2S2y!sV$tf>O;S2z!u-JA!u-%B!u-&{O3S2|Q2{O4S2}!u-:|f@O2!s,$!u-3~Q2}O2Q2}Q2~!u-230!u-530O2S31!sV${f?O;Q2zf0!}\-11112401!}\3f!}\+4!wt$!ua+AQ10g0359S32!#>h27!#8d4Q1<O5Q1?O2!sK@!#]G$uO1O1S33!sX&S34!s[Co!#]|&!#[{$35!s,%6!sh+7!tEE!s['8!s[+9!tEFq!s[%:!s[+;!s[CrO1S3!v+'S3=!t3FG!t3%>!s[+?!s[CHO1S3@!sV+A!sVCuO1S3B!sV+C!sVB35O1S3D!sV+E!t-CqO1S3F!sV+G!sVCGO1S3H!sV+I!vCF!xi&J!s[+K!z%F!s[&L!s[+M!s[CFO1!sS+N!{q$!s;%!}X1Q3L!s73J!s73!#NR00Q3F!s73D!s73B!s73@!s73>!s73<!s73:!s738!s736!s73!#^[00Q1!s{2S3OO2Q3O!vZ&3N!s/'2Q3LQ!sC2M!sC-J!sC3K!sC-H!sC3I!sC-F!sC3G!sC-D!sC3E!sC-B!sC3C!sC-@!sC3A!sC->!sC3?!sC-<!sC3=!sC-:!sC3;!sC-8!sC39!sC-6!sC37!sC-3!sC34!sC,1DQ1vO1S3P!sK2!{@83P!#7E0!sg&IO1S3Q!sgHQ!sg'3OQ3Q!y61!s401Q3P!sEA3!sEA6!sEA8!sEA:!sEA<!sEA>!sEA@!sEAB!sEAD!sEAF!sEAH!sEAJ!sEAL!sE@!#5:4!sJ4S3R!#@T83Of>!y,$f!v[2S3SQ3RO2Q3RQ3S!st3T!#@T5T!sS%!#LF$f;O3Q!#Dv%2!#Dv&2f0Q1_fCfAfBQ30Q2|Q1`Q3!u8+!#Hm4!#Bv+!#Hm0{!#Hm/3U!uG$1Q17fC!#Hm$3V!#Hm/C!#Hm$3WQ1lQ3U!uE-!#Hm:3V!#Hm+3WQ1n!s]G0!s]$!#Hm&3WQ!#HmCS3XO:S3YQ1_fDfBfC!wj6!#F&1B!v2%C!#F&$3ZO3S3[fAO2Q3[fA!t,3\!#Fw13[Q3ZO4S3]O2Q3]Q3\!xJ3^Q3[!#M]13^O2!wk=!t_,!wk03Z!wk1_!wU,D!wk&`!wk0D!wk&a!wk$_!wkG`!wk-a!wk$_!wkG`!wk-a!wkEO:Q3Yf1!#H`D!#Rm$Bf@fAQ2xQ2uQ1`Q2y!vY=!#MF+!{F1t!vY1b!vC,B!vY&c!vY0B!vY&d!vY$b!vYGc!vY-d!vY$b!vYGc!vY-d!{FGeO:Q2zO2Q16f=f<O2f1!#Kx%2!vK,!{[6!#:l0!#Pg,!#Kt<!sK/33O5S3f!#D:%g!sQ@6O5S3h!sQ&i!sQ@8O5S3j!sQ&k!sQ@:O5S3l!sQ&m!sQ@<O5S3n!sQ&o!sQ@>O5S3p!sQ&q!sQ@@O5S3r!sQ&s!sQ@BO5S3t!sQ&u!sQ@DO5S3v!sQ&w!sQ@FO5S3x!sQ&y!sQ@HO5S3z!sQ&{!sQ@JO5S3|!sQ&}!sQ@LO5S3~!sQ%40!yj@!#J[&S41!sV&2!#J^~!#J^~!#J^r43f?O2Q43!#Z@/!s@$!#FQ1FO1Q43!sR$!s?&4!#F2,3L!sC30!sC-J!sC2!xI+!#K4$!sC2{!sC-F!sC3y!sC-D!sC3w!sC-B!sC3u!sC-@!sC3s!sC->!sC3q!sC-<!sC3o!sC-:!sC3m!sC-8!sC3k!sC-6!sC3i!sC-3!sC3g!sC-P!sC2!|<9!#K+43Q!s_H!#J|'43!#J|~!#J|~!#J|~!#J|~!#J|~!#J|L45O2Q45Q44!s?36!yR$!#D{/46!#D{>!yo,d!s%LeQ3LQ41O3S47Q3Jg00aXS48!sB/Q3LO4Q3~O2S49O3S4:Q3HQ!sJ%!s[$Q49Q3JO4Q3|O2S4;O3S4<Q3F!sJ'!sV%;Q3HO4Q3zO2S4=O3S4>Q3D!sJ'!sV%=Q3FO4Q3xO2S4?O3S4@Q3B!sJ'!sV%?Q3DO4Q3vO2S4AO3S4BQ3@!sJ'!sV%AQ3BO4Q3tO2S4CO3S4DQ3>!sJ'!sV%CQ3@O4Q3rO2S4EO3S4FQ3<!sJ'!sV%EQ3>O4Q3pO2S4GO3S4HQ3:!sJ'!sV%GQ3<O4Q3nO2S4IO3S4JQ38!sJ'!sV%IQ3:O4Q3lO2S4KO3S4LQ36!sJ'!sV%KQ38O4Q3jO2S4MO3S4NQ33!sJ'!sV%MQ36O4Q3hO2S4OO3Q3P!sG'!sS%OQ33O4Q3f!$1X$!#G&$4!$ME$!#F7$!#Fx&!#Fn$4!#3Z-!$'l5!#Fn9!s]B3eO:f=!#w#%2!#Qn+!#5_%!#F%<!#mb,!#F%<!sK/33O5S4Q!#?]%R!sQ@6O5S4S!sQ&T!sQ@8O5S4U!sQ&V!sQ@:O5S4W!sQ&X!sQ@<O5S4Y!sQ&Z!sQ@>O5S4[!sQ&\!sQ@@O5S4]!sQ&^!sQ@BO5S4_!sQ&`!sQ@DO5S4a!sQ&b!sQ@FO5S4c!sQ&d!sQ@HO5S4e!sQ&f!sQ@JO5S4g!sQ&h!sQ@LO5S4i!sQ&j!yj@!#F%+k!sV&l!#F%~!#F%~!#F%smf@O2Q4mf!t_2S4n!vr&!#F%-m!sR$!s?&4l!sH,3L!sC3j!sC-J!sC3h!sC-H!sC3f!sC-F!sC3d!sC-D!sC3b!sC-B!sC3`!sC-@!sC3^!sC->!sC3\!sC-<!sC3Z!sC-:!sC3X!sC-8!sC3V!sC-6!sC3T!sC-3!sC3R!sC-P!sC2!|<9!#F%8!s_F!#F%+m!#F%~!#F%~!#F%~!#F%~!#F%~!#F%MoO2Q4oQ4n!s?3p!yR$!#F%0p!#F%>!yo,!#F%RkO3S4qQ3JQ!#E|/k!#E|$4iO2S4rO3S4s!#E|,!sV%r!#E|$4gO2S4tO3S4u!#E|,!sV%t!#E|$4eO2S4vO3S4w!#E|,!sV%v!#E|$4cO2S4xO3S4y!#E|,!sV%x!#E|$4aO2S4zO3S4{!#E|,!sV%z!#E|$4_O2S4|O3S4}!#E|,!sV%|!#E|$4]O2S4~O3S50!#E|,!sV%~!#E|$4[O2S51O3S52!#E|+!sV%51!#E|$4YO2S53O3S54!#E|+!sV%53!#E|$4WO2S55O3S56!#E|+!sV%55!#E|$4UO2S57O3S58!#E|+!sV%57!#E|$4SO2S59!#E|-!sS%59!#E|$4Q!#E|-5:Q1!#mU'!#E|'WQ1lQ5!~1/!#E|;!#n43!s]B3XO:f>!#E|%!$1y2Q!$1t<!#m[,!#E{<!sK/!$1g+5;!sN@!$1M'5<!sN@!$1@'5=!sN@!$13'5>!sN@!$1''5?!sN@!$0v'5@!sN@!$0n'5A!sN@!$0f'5B!sN@!$0^'5C!sN@!$0V'5D!sN@!$0N'5E!sN@!$0A'5F!sN@!$04'5G!yC@!#ET&!sS&H!#EQ~!#EQ~!#EQr5IO2Q5!$/+&5H!s/&!#D{$!sC2!$/5-J!sC3F!sC-H!sC3!$/R-F!sC3D!sC-D!sC3!$/o-B!sC3B!sC-@!sC3!$040!sC2@!sC-<!sC3!$0Q-:!sC3>!sC-8!sC3!$0n-6!sC3<!sC-3!sC3!$13-P!sC2!{`9!#D{7!s_G!#D{'5I!#D{~!#D{~!#D{~!#D{~!#D{~!#D{L5J!$/|85IfA!y,$!$&n/100S5KQ5JO2Q5JQ5K!st3L!$/|45L!sS%3Zf@O;!#>$$|!#\~%EfCfD!tL6!zq2C!zq%DQ!#>%>!sK/33O5S5M!#8/%N!sQ@6O5S5O!sQ&P!sQ@8O5S5!#]|%5R!sQ@:O5S5!#]|%5T!sQ@<O5S5!#]|%5V!sQ@>O5S5!#]|%5X!sQ@@O5S5!#]|%5Z!sQ@BO5S5!#]|%5\!sQ@DO5S5!#]|%5^!sQ@FO5S5!#]|%5`!sQ@HO5S5!#]|%5b!sQ@JO5S5!#]|%5d!sQ@LO5S5!#]|%5f!yj@!#\~'5!#^%%5h!#>S~!#>S~!#>SsifBO2Q5if!tp2S5!#\?,!~K+i!sR$!s?&5!#\D-L!sC3!#\D-J!sC3!#\D-H!sC3!#\D-F!sC3!#\D-D!sC3!#\D-B!sC3!#\D-@!sC3!#\D->!sC3!#\D-<!sC3!#\D-:!sC3!#\D-8!sC3!#\D-6!sC3P!sC-3!sC3!$LP-P!sC2!|<9!#?%8!s_F!#?%+i!#?%~!#?%~!#?%~!#?%~!#?%~!#?%MkO2Q5kQ5j!s?3l!yR$!#\~/5l!#\~>!yo,!#\~Q5gO3S5m!#\~25g!#\~$5eO2S5nO3S5o!#\~+!sV%5n!#\~$5cO2S5pO3S5q!#\~+!sV%5p!#\~$5aO2S5rO3S5s!#\~+!sV%5r!#\~$5_O2S5tO3S5u!#\~+!sV%5t!#\~$5]O2S5vO3S5w!#\~+!sV%5v!#\~$5[O2S5xO3S5y!#\~+!sV%5x!#\~$5YO2S5zO3S5{!#\~+!sV%5z!#\~$5WO2S5|O3S5}!#\~,!sV$5|!#\~$5UO2S5~O3S60!#\~,!sV$5~!#\~$5SO2S61O3S62!#\~+!sV%61!#\~$5QO2S63O3S64!#\~+!sV%63!#\~$5OO2S65!#\~-!sS%65!#\~$5M!#\~-66Q1!$Cj&E!$D$$67!$D$/E!$D$$68Q1lQ6!%;a0!#]:867!#]:+68Q1n!s]G0!s]$!$D$&68!$G[FS69Q12!$to+0O1fDO3pB0125g01KZQ10fCO!sI,Q69O1fCO3ef@f1O6i292_H!sW$9i2:2Hc!s2$:f0O1!$t<$!s0,!$tF$i2;1bn0112;01!u6%f1!sI&;!sI%!sDA!s+$1f0O1!%'{/5f4!w^%!%'x&!%'@%D!$u|-E!$u|2i2<1oi2=1z!%4j$<01!%4j$=00!tG+<!te41!te:!$K,$5i2>2t0!s2$>i2?5roo!s5&?i2@5codes!s5$@i2A4len!s4%Ai2B2ty!s2$Bo").
Qed.

(** the root and max fields, in their construction shapes *)
Lemma it_pre_go_rootmax : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st ->
  x_max c = it_findmax 15%nat MAXBITS (it_count (Z.to_nat codes) 0 lens zzero)
  /\ x_root c
     = (let mx := it_findmax 15%nat MAXBITS
                    (it_count (Z.to_nat codes) 0 lens zzero) in
        let r1 := if Z.ltb mx root0 then mx else root0 in
        let mn := it_findmin 16%nat 1 mx
                    (it_count (Z.to_nat codes) 0 lens zzero) in
        if Z.ltb r1 mn then mn else r1).
Proof.
  intros ty lens codes root0 t0 c st H.
  unfold it_pre in H. cbv zeta in H.
  destruct (Z.eqb (it_findmax 15%nat MAXBITS
                     (it_count (Z.to_nat codes) 0 lens zzero)) 0);
    [discriminate H|].
  destruct (it_kraft 15%nat 1 1 (it_count (Z.to_nat codes) 0 lens zzero))
    as [lft|]; [|discriminate H].
  destruct (it_incomplete ty lft _); [discriminate H|].
  destruct (it_enough ty _); [discriminate H|].
  injection H as Hc _. rewrite <- Hc. cbn [x_root x_max].
  split; reflexivity.
Qed.

(** ** THE ENDPOINT: [dyn_amb_wb]'s content, with the CODES guard *)

Theorem it_model_amb : forall ty lens codes root0 cs k o,
  amb_ok cs ->
  it_wf ty lens codes root0 ->
  (ty = CT_CODES -> forall i, 0 <= i < codes -> lens i <= root0) ->
  it_model ty lens codes root0 (fun i => cs (k + i)) = Some o ->
  amb_ok (codes_wb cs k (o_tbl o)).
Proof.
  intros ty lens codes root0 cs k o Hamb Hwf Hguard Hmodel.
  rewrite amb_ok_iff in Hamb.
  rewrite amb_ok_iff.
  assert (Ht0 : forall j, AmbE ((fun i => cs (k + i)) j))
    by (intro j; apply Hamb).
  assert (Hwb : forall t, (forall j, AmbE (t j)) ->
            forall i, AmbE (codes_wb cs k t i)).
  { intros t Htt i. unfold codes_wb.
    destruct (Z.leb k i); [apply Htt | apply Hamb]. }
  destruct Hwf as (Hc0 & Hlens & Hroot0 & Hkinds).
  assert (Hcodes : 0 <= codes) by lia.
  unfold it_model in Hmodel.
  destruct (it_pre ty lens codes root0 (fun i => cs (k + i)))
    as [ | temp | | c st] eqn:Hpre.
  - injection Hmodel as <-. cbn [o_tbl]. exact (Hwb _ Ht0).
  - rewrite (it_pre_empty_shape _ _ _ _ _ _ Hpre) in Hmodel.
    injection Hmodel as <-. cbn [o_tbl].
    apply Hwb. intro j.
    apply amb_tset; [apply amb_tset; [exact Ht0|]|]; apply AmbE_marker; lia.
  - injection Hmodel as <-. cbn [o_tbl]. exact (Hwb _ Ht0).
  - destruct (cov_pre ty lens codes root0 (fun i => cs (k + i)) c st
                Hcodes Hlens Hroot0 Hpre) as [Hctx Hinv].
    pose proof (ledger_pre ty lens codes root0 (fun i => cs (k + i)) c st
                  Hcodes Hlens Hroot0 Hpre) as Hled.
    assert (Hcty : ty = x_type c)
      by (symmetry; exact (it_pre_go_type ty lens codes root0 _ c st Hpre)).
    pose proof (it_pre_go_codesf ty lens codes root0 _ c st Hpre) as Hcodc.
    assert (Hcod : 0 < x_codes c) by lia.
    assert (Hamb0 : forall j, AmbE (s_tbl st j))
      by (rewrite (it_pre_go_tbl ty lens codes root0 _ c st Hpre);
          exact Ht0).
    pose proof (it_pre_go_work ty lens codes root0 _ c st Hpre) as Hwk.
    assert (Hwr : forall s, 0 <= x_work c s < codes)
      by (intro s; rewrite Hwk; apply sort_work_range; lia).
    assert (Hty3 : x_type c = CT_LENS \/ x_type c = CT_DISTS
                   \/ x_max c <= x_root c).
    { destruct Hkinds as [(Hk & Hcap)|[(Hk & Hcap)|(Hk & Hcap)]];
        [right; right | left; rewrite <- Hcty; exact Hk
        | right; left; rewrite <- Hcty; exact Hk].
      (* CODES: the guard forces every length under root0, so max <= root *)
      specialize (Hguard Hk).
      destruct (it_pre_go_rootmax ty lens codes root0 _ c st Hpre)
        as [Hmxf Hrootf].
      pose proof Hctx as (Hroot & _ & Hmx & Hmxnz & Hmxz & Hnn & _ & _
                          & Hcnt0 & _ & _ & _ & Hrootmx).
      (* the max length is realised by a live symbol *)
      assert (Hex : exists j, 0 <= j < codes /\ lens j = x_max c).
      { assert (Hnz : sw_cnt lens codes (x_max c) <> 0) by exact Hmxnz.
        unfold sw_cnt in Hnz.
        rewrite it_count_spec in Hnz. unfold zzero, zconst in Hnz.
        assert (Hp : 0 < zcount (Z.to_nat codes) 0 lens (x_max c)).
        { pose proof (zcount_nonneg (Z.to_nat codes) 0 lens (x_max c)).
          lia. }
        destruct (zcount_pos_ex _ _ _ _ Hp) as [j [Hj Hl]].
        exists j. split; [lia | exact Hl]. }
      destruct Hex as [j [Hj Hlj]].
      assert (Hmxr0 : x_max c <= root0)
        by (rewrite <- Hlj; apply Hguard; exact Hj).
      rewrite Hmxf in Hmxr0 |- *. rewrite Hrootf.
      cbv zeta.
      apply clamp_ge. exact Hmxr0. }
    assert (Hhere : forall st', LeafShape ty (it_here c st')).
    { intros st'.
      destruct Hkinds as [(Hk & Hcap)|[(Hk & Hcap)|(Hk & Hcap)]].
      - subst ty.
        apply (here_leafshape_codes c st'
                 (it_pre_go_codes_match lens codes root0 _ c st Hpre)).
        intro s. pose proof (Hwr s). lia.
      - subst ty.
        destruct (it_pre_go_lens_arrays lens codes root0 _ c st Hpre)
          as (Hm & Hb & He).
        apply (here_leafshape_lens c st' Hm Hb He).
        intro s. pose proof (Hwr s). lia.
      - subst ty.
        destruct (it_pre_go_dists lens codes root0 _ c st Hpre)
          as (Hm & Hb & He).
        apply (here_leafshape_dists c st' Hm Hb He).
        intro s. pose proof (Hwr s). lia. }
    destruct (it_loop (S (Z.to_nat codes)) c st) as [r|] eqn:Hloop;
      [|discriminate Hmodel].
    pose proof (amb_loop (S (Z.to_nat codes)) ty c (sw_cnt lens codes) st r
                  Hcty Hty3 Hcod Hhere Hctx Hinv Hled Hamb0 Hloop) as HA.
    destruct r as [st'|st'|tt].
    + discriminate Hmodel.
    + injection Hmodel as <-. cbn [o_tbl]. exact (Hwb _ HA).
    + injection Hmodel as <-. cbn [o_tbl]. exact (Hwb _ HA).
Qed.

Print Assumptions amb_step.
Print Assumptions amb_break_finish.
Print Assumptions it_model_amb.
