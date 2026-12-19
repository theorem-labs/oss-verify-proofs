(** * Bridge.DEmit.BrBlTree — pair D30 (build half): [build_bl_tree], S5 vs RT.

    [build_bl_tree] is two [scan_tree]s ([BrScanTree]), a [build_tree] on
    the bit-length tree ([BrBuildTree]), the scan for the last non-zero
    bit-length code in [bl_order], and an [opt_len] update; both models
    run the same steps.  The extra facts this composition needs are S5
    frames: a [scan_tree] keeps every tree array's length ([scan_tree_lens]),
    and the other trees' lengths and max codes, which [trel] carries. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState Trees TreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DTreeDefs BrScanTree BrBuildTree BrTally.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_BrBlTree () := KReplay.lz_vm "##nBI99OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit1Z<DeflateState=d!s3%_state00!t-s7tree_id00I47Corelib7Numbers7BinNums1Z00C;!tFb6Bridge5DEmit9!s+$Defs2TM9!tQ$lensC56Stdlib6ZArith6BinInt1Z3eqbC!upr3LenK!uj?1!v0,4Init9Datatypes4bool!vP/!sF3prod00K!sFA1!tL@2!sD=8positive!sKI1!sKG3!xO|DT>scan_!xT%oop!xT<6to_nat!xt=add!xts7set_!xxC3C:!v;o8BrBlTree!v7%loop!{e%!uRr;set!w=%dl!t&f6ZIface7arr_setC!#48w!txo6wrap16C!}=15Logic8eq_ind_r!t=m3arr!v3s8ds_depthI!u;73and!#453!sA%2eq00!xcrlen!uVs?ds_dyn_l!xk$fc!t-s@set!t/-!yth!u7>!t-}d!v?z!t-1!u6u=ds_bl_!u4z!t+/!u2u;!t+%coun!#5Dtds_heap!}Ym;!}Y&!#7Bg!#:N%8S5FieldsQ!}^2__!|gt!tAAdl!tA~!tA3d!u\~!u\:d!u\~!u\2O!}I0!t?~!t?7!uX~!uX,M!}o-!t=~!t='I!~&&!t9~!t9'J!#>N&!t:5K!#4Pr!s~$id01!#5Rr!#=''d!#3B~!#3B+!{K/!tA~!tA/!{M/d!#3B~!#3B+!u\~!u\5d!u\~!u\2!#4]:!t?~!t?,!uX~!uX,!#4]8!t=|!#4]4!t9|!#4]5!t:'!#4]{2!#4]r>set!#E<n!z-7!#4[4!t?~!t?1!{I'!t?~!t?'d!uX~!uX8d!uX~!uX0M!#4S5!t=~!t=/!uT~!uT'K!#4O3!t;~G!#4M/!t7~H!#4K0!t8,!#4I{!#e;~9!#e;'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  S5 frames for [scan_tree]                                             *)
(* ------------------------------------------------------------------------- *)

Ltac split_ifs := repeat match goal with |- context [if ?c then _ else _] => destruct c end.

Lemma set_Freq_TB_lens : forall s n v, TM.tree_lens s -> TM.tree_lens (DS.set_Freq s DS.TB n v).
Proof.
  intros s n v H. unfold DS.set_Freq. cbn [DS.set_tree_fc DS.tree_fc]. unfold TM.tree_lens in *.
  autorewrite with s5f_bl_tree_fc. rewrite arr_len_set. exact H.
Qed.

Lemma scan_loop_lens : forall f s t mc n p q c mx mn,
  TM.tree_lens s -> TM.tree_lens (DT.scan_tree_loop f s t mc n p q c mx mn).
Proof.
  induction f as [|f IH]; intros s t mc n p q c mx mn H; cbn [DT.scan_tree_loop]; [exact H|].
  destruct (n <=? mc); [|exact H]. cbv zeta.
  destruct (_ && _); [apply IH; exact H|].
  destruct (DT.tree_counts _ _) as [mx' mn']. apply IH.
  split_ifs; repeat apply set_Freq_TB_lens; exact H.
Qed.

Lemma scan_tree_lens : forall s t mc, TM.tree_lens s -> TM.tree_lens (DT.scan_tree s t mc).
Proof.
  ltac2:(KReplay.run1z (kr_t_BrBlTree ()) [] "##bvp%1p%2p'2g0000S10g001PS11g002jS12g003HS13f2O1g004mg005JS14f3f2g006^S15O3Q15O2S16g007<S17Q17Q13g007\S18Q12!s%$0!s=$!s5&O2S19f0g008<S1:!s;%g008\S1;g009:S1<g009_S1=Q1<Q!s+&<Q!s=$:DS1>O1O1S1?O1S1@O1S1AO1!s$%S1BQ1;!sY$!sK&CO4S1DQ!t7'!sD'!sG,EO1S1F!s>$!sw$GO4S1Hn010!s#$20000g00:iS1Ig00<SS1Jg00=3S1Kf5!s^$>O1O2S1L!vI$=PS1Mf7f6Q1L!t<-!s%D!tV$N!u?'!s$5S1OO4f6f5Q15g00>hS1P!tI$Q14!t=%!wV%f1f0O:i201xi219max_counti229min!s3%n20011!uR$121!s%$2O1!w\$?FS1QQ1JQ1Kf2!uU/RO1S1SQ1Mf4f3Q1RQ1OO4S1Tf3f2Q15Q!t]-!sG$5O3S1U!s@$BQ1CQ11!y1%@lS1Vf5!t;$BHS1W!xn%CZS1Xf5f0O2Q1Kf3!tI/Yg00E2Q1OO1S1ZO4O3O1f3g00FCS1[g00FaS1\g00GoS1]f4O1Q!s5$IHS1^g00IcS1_!t5%J=S1`!s1%KOS1ag00LoS1bf5Q!tX'NPS1cf5O1Q1YQ1ZO4S1dO2S1eO1O!yW+<!x%-A!wn1fO3S1gQ1^Q!tC$Q!t>$Q1cQ!sh'!sG$h!sG2g00P0S1iQ!t64!y'&S1jO3S1k!s^5QPS1l!s^+!sL$m!sL5S0S1n!t+2!s%%?!u2,oO3S1p!sc5TNS1q!sc+!sL$r!sL5UlS1s!t1/<Q1@!t#%tO3S1u!sY5WHS1v!v8/!sF/f0O2S1w!vP&xO2!s$1i231apB0123Q1[Q1\Q1v!xk&!t7$!wJ%!w/%!vU%!v5%!uV%!u6%!ta%x!wq1]f5!wp-yO2S1z!tI1!tD1s!tDS!t;%wQ1tO3!v22Q1v!tL-Q!tL%{O2S1|!tO=q!tOM!tI+!x3$}!tL4s!tL'!ti$!tG$~O2S20!tJ;n!tJG!t65q!t6'oO3Q!t1%1O2S2!t4:l!t4A!uL+jO3S2!vr5n!t<-S24Q!t:%5O2S26!t=7i!t=:!t%6l!t%'!tI$7Q!s|%8!s|7W!sW$c!t&%R!#3b$29!t51x!t/4i!t/0:Q28O2S2;!t,5a!u'/!sn5d!yj'!sb4!#4R+f4!t9%2!sd4a!{z/2<!sF+f0!s{/i241z!t$$4f1!sa&29O2g00X`S2=!uw5O6Q1aQ1bf4!sO$S2>O1g00Z6!s7&O6Q1cQ!s<&[i!s<-i!s<']\!s<-l!s<'_O!s<-n!s<'aB!s<-q!s<'c3!s<-s!s<'dd!s<-v!s<'fS!s<-]!s<'h>!s<-3!s<$eQ13Q1Vf4g00ijS2?!xo'Xf4Q2?O2!uy+3!sS$!x3%]!x3/!wG0g00kDS2@!#:I&!z9&!#:D'2AO2S2B!wl-C!sk4cQ!sG0D!z'5!sG+!z+$E!{U5!sG1F!|y5!sG+!|z$G!sG4q!sG1H!sG4s!sG+tO3S2I!sG4v!u</Q!#8g4!#8b<!v1%!un%!uS%!u8%!tu%!tZ%2IQ!#8=L!swE!#7]I!so>!#6zH!sg8!#6M:!yV'!#48/J!sp9!#5xD!sW0!#5x32A!yD&!#5q%K!su7c!su4!#4p$2:Q2KO2S2LO!#5FRc!#4`/MQ!si4!#7i,!#5M-!#53$2M!tM&!#5?-!u;'!u8-!#5>,JO2Q!#59%l!#5942@f4!sJ$S2NO1g00le!s7&!#59%!s<%nX!s<-i!s<&10K!s<-l!s<'2>!s<-n!s<'41!s<-q!s<'5b!s<-s!s<'7S!s<-v!s<'9B!s<-]!s<':m!s<-3!s<$!#59,1<YS2O!#59/O!#59U1>3S2P!#59+q!#590QO2S2R!xE-S!xe5Q!sG0TQ!#595R!#4p,UQ!#595!sG/VQ!#595R!#4p,WQ!#595!sG/XQ!#595R!#59,YQ!#595R!#59Y!v1$!un%!uS%!u8%!tu%!tZ%2Y!#59N!swD!#59=!x4'!#3o/Z!t$E!#5JI!sg:!#EF42QO!#EB/[!t,;l!t,A3!s+$4Q2[O2S2\!sj9i!sj;!sd%7Q2\O2S2]!sb7c!sb4!#5_+]O2S2^O!#5_E2MQ!sO4!z\,!#5EA27!u[&!#5Q-!vY'!vV2!#5U,Z!#5U+q!#5U5Pf4!sJ$S2_O1g01?R!s7&!#5U%!s<%AC!s<-i!s<'C4!s<-l!s<'De!s<-n!s<'FV!s<-q!s<'HE!s<-s!s<'J!s~/v!s<'Ka!s<-]!s<'MJ!s<-3!s<$!#5U-O4S2`!#5U/`!#5U1i251tn011250003010101!sh$TO1eS2aO;Q1QQ1SQ!#YK5!#Y?$FQ1GQ2aO;i261b!sr$601020101pB212!ti$!#_`29Q16Q1DQ!#]m2Q1IQ1JQ1YO1Q1Mf5f4Q1YQ1OO!#Z`&!#Zr-!sD$!#\Q-!#\28eQ13g01PNf3f2f1!uo&71H!yD$7i282mc!s2$8!s+$5i291s!s1$9o").
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The last non-zero bit-length code                                     *)
(* ------------------------------------------------------------------------- *)

Lemma bl_order_agree : forall i, 0 <= i -> arr_get DS.bl_order_a i = RT.bl_order i.
Proof. intros i Hi. unfold DS.bl_order_a, RT.bl_order. rewrite arr_of_list_zlist by exact Hi. reflexivity. Qed.

Lemma bl_order_range : forall i, 0 <= i < 19 -> 0 <= RT.bl_order i < 19.
Proof.
  intros i Hi. assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9
                           \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  assert (Hb : (0 <=? RT.bl_order i) && (RT.bl_order i <? 19) = true)
    by (repeat destruct E as [->|E]; try subst i; vm_compute; reflexivity).
  apply andb_prop in Hb. destruct Hb as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
Qed.

Lemma bbl_agree : forall f g s (B : RT.Tree) mb,
  (forall i, 0 <= i < 19 -> DS.Len s DS.TB i = RT.t_len B i) ->
  2 <= mb <= 18 -> (Z.to_nat (mb - 2) <= f)%nat -> (Z.to_nat (mb - 2) < g)%nat ->
  DT.build_bl_tree_loop f s mb = RT.bbl_scan g B mb.
Proof.
  induction f as [|f IH]; intros g s B mb HL Hmb Hf Hg.
  - destruct g as [|g]; [lia|]. cbn [DT.build_bl_tree_loop RT.bbl_scan].
    replace mb with 2 by lia. reflexivity.
  - destruct g as [|g]; [lia|]. cbn [DT.build_bl_tree_loop RT.bbl_scan].
    destruct (Z.leb_spec 3 mb) as [H3|H3].
    + replace (mb <? 3) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite bl_order_agree by lia. rewrite (HL (RT.bl_order mb)) by (apply bl_order_range; lia).
      destruct (negb (RT.t_len B (RT.bl_order mb) =? 0)); [reflexivity|].
      apply IH; [exact HL | lia | lia | lia].
    + replace (mb <? 3) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma s5_bbl_eq : forall s,
  DT.build_bl_tree s =
  (let s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s) in
   let s2 := DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1) in
   let s3 := DT.build_tree s2 DS.TB in
   let mb := DT.build_bl_tree_loop 17 s3 (DS.BL_CODES - 1) in
   (DS.set_opt_len s3 (wrap64 (DS.ds_opt_len s3 + 3 * (mb + 1) + 5 + 5 + 4)), mb)).
Proof. reflexivity. Qed.

Lemma rt_bbl_eq : forall ts,
  RT.build_bl_tree ts =
  (let t1 := scan_ts RT.TK_L (RT.ts_maxcode ts RT.TK_L) ts in
   let t2 := scan_ts RT.TK_D (RT.ts_maxcode t1 RT.TK_D) t1 in
   let t3 := RT.build_tree RT.TK_BL t2 in
   let mbi := RT.bbl_scan (Z.to_nat RT.BL_CODES + 1) (RT.ts_trees t3 RT.TK_BL) (RT.BL_CODES - 1) in
   (mbi, RT.set_optlen (RT.u64 (RT.ts_optlen t3 + 3 * (mbi + 1) + 5 + 5 + 4)) t3)).
Proof. reflexivity. Qed.

Lemma scan_ts_trees : forall k mc ts j, j <> k -> j <> RT.TK_BL ->
  RT.ts_trees (scan_ts k mc ts) j = RT.ts_trees ts j.
Proof.
  intros k mc ts j H1 H2. unfold scan_ts. cbn [RT.set_tree RT.set_trees RT.ts_trees].
  replace (j =? RT.TK_BL) with false by (symmetry; apply Z.eqb_neq; exact H2).
  replace (j =? k) with false by (symmetry; apply Z.eqb_neq; exact H1). reflexivity.
Qed.

Lemma scan_ts_maxcode : forall k mc ts, RT.ts_maxcode (scan_ts k mc ts) = RT.ts_maxcode ts.
Proof. reflexivity. Qed.

Theorem br_build_bl_tree : forall s ts,
  trel s ts -> TM.tree_lens s ->
  scan_ok s DS.TL (DS.ds_l_max_code s) -> DS.ds_l_max_code s < DS.L_CODES ->
  scan_ok s DS.TD (DS.ds_d_max_code s) ->
  GBM.bt_safe (let s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s) in
               DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1)) DS.TB ->
  snd (DT.build_bl_tree s) = fst (RT.build_bl_tree ts)
  /\ trel (fst (DT.build_bl_tree s)) (snd (RT.build_bl_tree ts))
  /\ TM.tree_lens (fst (DT.build_bl_tree s)).
Proof.
  intros s ts HT HL HsL HmcL HsD HS.
  rewrite s5_bbl_eq, rt_bbl_eq. cbv zeta in HS |- *.
  pose proof HT as HT'. unfold trel in HT'. cbv zeta in HT'.
  destruct HT' as (_ & _ & _ & HdD & _ & _ & _ & _ & _ & EL & ED & _).
  (* scan TL *)
  pose proof (br_scan_tree' s ts DS.TL (DS.ds_l_max_code s) HT HL HsL HmcL) as T1.
  cbn [tk_of] in T1. rewrite EL in T1 at 2.
  set (s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s)) in *.
  set (t1 := scan_ts RT.TK_L (RT.ts_maxcode ts RT.TK_L) ts) in *.
  assert (L1 : TM.tree_lens s1) by (apply scan_tree_lens; exact HL).
  pose proof T1 as T1'. unfold trel in T1'. cbv zeta in T1'.
  destruct T1' as (_ & _ & _ & HdD1 & _ & _ & _ & _ & _ & _ & ED1 & _).
  assert (ED1s : DS.ds_d_max_code s1 = DS.ds_d_max_code s).
  { rewrite ED1, ED. subst t1. rewrite scan_ts_maxcode. reflexivity. }
  assert (HsD1 : scan_ok s1 DS.TD (DS.ds_d_max_code s1)).
  { destruct HsD as (Hne & H0 & H1 & H15). rewrite ED1s.
    split; [exact Hne|]. split; [exact H0|]. split; [exact H1|].
    intros i Hi. cbn [TM.tsize] in H1. unfold DS.Len, DS.tree_dl in *.
    rewrite (HdD1 i) by (unfold DS.D_CODES; lia). subst t1.
    rewrite scan_ts_trees by (unfold RT.TK_D, RT.TK_L, RT.TK_BL; lia).
    rewrite <- (HdD i) by (unfold DS.D_CODES; lia). apply H15. exact Hi. }
  (* scan TD *)
  pose proof (br_scan_tree' s1 t1 DS.TD (DS.ds_d_max_code s1) T1 L1 HsD1
                ltac:(destruct HsD1 as (_ & _ & H1 & _); cbn [TM.tsize] in H1; unfold DS.L_CODES; lia)) as T2.
  cbn [tk_of] in T2. rewrite ED1 in T2 at 2.
  set (s2 := DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1)) in *.
  set (t2 := scan_ts RT.TK_D (RT.ts_maxcode t1 RT.TK_D) t1) in *.
  assert (L2 : TM.tree_lens s2) by (apply scan_tree_lens; exact L1).
  (* build_tree TB *)
  pose proof (br_build_tree s2 t2 DS.TB T2 L2 HS) as T3. cbn [tk_of] in T3.
  pose proof (br_build_tree_lens s2 t2 DS.TB T2 L2 HS) as L3.
  set (s3 := DT.build_tree s2 DS.TB) in *.
  set (t3 := RT.build_tree RT.TK_BL t2) in *.
  pose proof T3 as T3'. unfold trel in T3'. cbv zeta in T3'.
  destruct T3' as (_ & _ & _ & _ & _ & HbD3 & _ & _ & _ & _ & _ & _ & _ & _ & EOL3 & _).
  assert (EMB : DT.build_bl_tree_loop 17 s3 (DS.BL_CODES - 1)
                = RT.bbl_scan (Z.to_nat RT.BL_CODES + 1) (RT.ts_trees t3 RT.TK_BL) (RT.BL_CODES - 1)).
  { apply bbl_agree.
    - intros i Hi. unfold DS.Len, DS.tree_dl. apply HbD3. unfold DS.BL_CODES. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. cbn. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. cbn. lia. }
  rewrite EMB. cbn [fst snd].
  split; [reflexivity|]. split.
  - unfold trel in *. cbv zeta in *. autorewrite with s5f_opt_len.
    cbn [RT.set_optlen RT.ts_trees RT.ts_blcount RT.ts_heap RT.ts_depth RT.ts_maxcode RT.ts_heaplen
         RT.ts_heapmax RT.ts_optlen RT.ts_statlen RT.ts_matches].
    destruct T3 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
    repeat (split; [assumption|]). split; [|split; assumption].
    rewrite A15, wrap64_mod. reflexivity.
  - unfold TM.tree_lens in *. autorewrite with s5f_opt_len. exact L3.
Qed.

(** The same pair with the distance tree's scan condition read after the
    literal tree's scan (the state S5's [tree_phase] describes). *)
Theorem br_build_bl_tree_x3 : forall s ts,
  trel s ts -> TM.tree_lens s ->
  scan_ok s DS.TL (DS.ds_l_max_code s) -> DS.ds_l_max_code s < DS.L_CODES ->
  (let s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s) in scan_ok s1 DS.TD (DS.ds_d_max_code s1)) ->
  GBM.bt_safe (let s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s) in
               DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1)) DS.TB ->
  snd (DT.build_bl_tree s) = fst (RT.build_bl_tree ts)
  /\ trel (fst (DT.build_bl_tree s)) (snd (RT.build_bl_tree ts))
  /\ TM.tree_lens (fst (DT.build_bl_tree s)).
Proof.
  intros s ts HT HL HsL HmcL HsD1 HS.
  rewrite s5_bbl_eq, rt_bbl_eq. cbv zeta in HS, HsD1 |- *.
  pose proof HT as HT'. unfold trel in HT'. cbv zeta in HT'.
  destruct HT' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EL & _).
  pose proof (br_scan_tree' s ts DS.TL (DS.ds_l_max_code s) HT HL HsL HmcL) as T1.
  cbn [tk_of] in T1. rewrite EL in T1 at 2.
  set (s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s)) in *.
  set (t1 := scan_ts RT.TK_L (RT.ts_maxcode ts RT.TK_L) ts) in *.
  assert (L1 : TM.tree_lens s1) by (apply scan_tree_lens; exact HL).
  pose proof T1 as T1'. unfold trel in T1'. cbv zeta in T1'.
  destruct T1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ED1 & _).
  pose proof (br_scan_tree' s1 t1 DS.TD (DS.ds_d_max_code s1) T1 L1 HsD1
                ltac:(destruct HsD1 as (_ & _ & H1 & _); cbn [TM.tsize] in H1; unfold DS.L_CODES; lia)) as T2.
  cbn [tk_of] in T2. rewrite ED1 in T2 at 2.
  set (s2 := DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1)) in *.
  set (t2 := scan_ts RT.TK_D (RT.ts_maxcode t1 RT.TK_D) t1) in *.
  assert (L2 : TM.tree_lens s2) by (apply scan_tree_lens; exact L1).
  pose proof (br_build_tree s2 t2 DS.TB T2 L2 HS) as T3. cbn [tk_of] in T3.
  pose proof (br_build_tree_lens s2 t2 DS.TB T2 L2 HS) as L3.
  set (s3 := DT.build_tree s2 DS.TB) in *.
  set (t3 := RT.build_tree RT.TK_BL t2) in *.
  pose proof T3 as T3'. unfold trel in T3'. cbv zeta in T3'.
  destruct T3' as (_ & _ & _ & _ & _ & HbD3 & _ & _ & _ & _ & _ & _ & _ & _ & EOL3 & _).
  assert (EMB : DT.build_bl_tree_loop 17 s3 (DS.BL_CODES - 1)
                = RT.bbl_scan (Z.to_nat RT.BL_CODES + 1) (RT.ts_trees t3 RT.TK_BL) (RT.BL_CODES - 1)).
  { apply bbl_agree.
    - intros i Hi. unfold DS.Len, DS.tree_dl. apply HbD3. unfold DS.BL_CODES. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. cbn. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. cbn. lia. }
  rewrite EMB. cbn [fst snd].
  split; [reflexivity|]. split.
  - unfold trel in *. cbv zeta in *. autorewrite with s5f_opt_len.
    cbn [RT.set_optlen RT.ts_trees RT.ts_blcount RT.ts_heap RT.ts_depth RT.ts_maxcode RT.ts_heaplen
         RT.ts_heapmax RT.ts_optlen RT.ts_statlen RT.ts_matches].
    destruct T3 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
    repeat (split; [assumption|]). split; [|split; assumption].
    rewrite A15, wrap64_mod. reflexivity.
  - unfold TM.tree_lens in *. autorewrite with s5f_opt_len. exact L3.
Qed.

Print Assumptions br_build_bl_tree.
Print Assumptions br_build_bl_tree_x3.
