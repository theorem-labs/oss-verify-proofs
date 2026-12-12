(*           (Part D, unit E, E3 route (iii),           ): deflate_rle on the dsl image (D6U), the model side.
   The run-length the scan finds ([r_ml]), the literal and the distance-1 tally states in the binary's store order
   ([rlit_st], [rdist_st]), the body split ([r_body], [r_body_eq]), the per-iteration safety ([rle_safe6u]) and the lz
   contract instance [deflate_rle_run6u] (frame 464 = deflate_slow's: own frame 128 + _tr_flush_block's 336). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr FillWinMem TreeMem BitsModel BitsModel2 FlushBlockModel DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import DeflBlkApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import DeflHuff6u_M. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflRle6u_M () := KReplay.lz_vm "##mUI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C35stdpp7tactics<f_equal_helpI47Corelib4Init9Datatypes4bool00!sF=prod00K!sFA1C!uTs@set_dyn_dtree_fc!t0}l!t0{<set_sym_next!t+t?set_pending_buf!t/g6ZIface7arr_set!y+,7Numbers7BinNums1Z00!uHt>ds!uG056Stdlib6ZArith6BinInt1Z3add!tKxlit_bufsize!t-t;ds!xzp!wq&5wrap8!swn6wrap16K!xi?2!sD=8positive03!x-<6shiftr!skG2!xs=sub!|buds_match_length!tqG1!tTx!#4Gr!~8/ge!#4<t=!vO%_code_a!v1|!#8\{6d!u1$C;!s~U4D17b3D6U;DeflRle6u_M3FXG6rdist0!{%=eq!{%u:!#3n%end!#=K15Logic2eq01!#=e<list01I4!u%&9micromega:ZM!s1';!u>%!t|$!#>y>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!y#?!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!z]4!#Ej21I!z};0!t:A=!t:0C!yw<4fi!tS/!#;-51C!tQ76eq_!s`$!zx>3!sD@!#9%t;set_!#5r%K!t's7!t#$i!#I]v7!u&~!u&%2!u&t8set_Freq!x4vym_buf_s!#=8u4!u%k5Trees=tr_tally_dis!t|u9MIN_MATCH!#<,<le!#<,t<ds_lookahea!#K't9MAX!uL%!#Uef:!t%&Blk8loop_out!#<~=6option00C!#6w;and!vqh9!th&Lz;fill_windowK!thC1K!v4{3K!uLqblock!#Yp%!u+}2!vPD!#54t@set!#Lr/!}6>t!}6u;ds_strstar!#3[g!vv/rle_cmpk!vt<3na!w;?!sE$!#;Jt9ds!|/&!ugr<!ug&_loop!#6$tset!wqp!t+0=set!#7/p!#:U$<!#:U'litI!~s}0!x:r;flush_!t1$!#3v{1!#8h;3snd!sC=fst!#S?q_re!szr9!sz%_!#A:h!v]-@!#kN&rle_body!v%sbody".
(*         (E16 raw deflate,           ): the step's fill conjunct asks rb_wrap (wrap 0 or 1), not wrap 1. *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Definition DRLE_FRAME6u : Z := 464.
Definition DRLE_FR6u : Z := 128.

Definition A6U_DEFLATE_RLE : Z := AddrU.f_deflate_rle.

Definition deflate_rle_run6u (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6u ROM A6U_DEFLATE_RLE DRLE_FRAME6u deflate_rle SAFE.

(* ------------------------------------------------------------------ *)
(* The scan                                                            *)
(* ------------------------------------------------------------------ *)

(* the first three bytes after prev = window[strstart - 1] all equal prev *)
Definition r_ok3 (s : deflate_state) : bool :=
  snd (rle_cmpk 3%nat (ds_window s) (arr_get (ds_window s) (ds_strstart s - 1)) (ds_strstart s - 1)).

(* the run the full scan finds, MAX_MATCH - (strend - scan) *)
Definition r_scanv (s : deflate_state) : Z :=
  let w := ds_window s in
  let prev := arr_get w (ds_strstart s - 1) in
  let strend := ds_strstart s + MAX_MATCH in
  MAX_MATCH - (strend - rle_cmp_loop 33%nat w prev (fst (rle_cmpk 3%nat w prev (ds_strstart s - 1))) strend).

(* match_length after the scan, capped by lookahead; 0 when no scan or no run *)
Definition r_ml (s : deflate_state) : Z :=
  if (MIN_MATCH <=? ds_lookahead s) && (0 <? ds_strstart s) && r_ok3 s then
    (if ds_lookahead s <? r_scanv s then ds_lookahead s else r_scanv s)
  else 0.

(* the state the scan leaves (match_length := 0, then the run's length stored), from the state after the fill *)
Definition r_scan_st (s1 : deflate_state) : deflate_state :=
  set_match_length (set_match_length s1 0) (r_ml (set_match_length s1 0)).

(* the model's scan, from the state with match_length := 0 *)
Lemma r_scan_eq : forall s1,
  (let s := set_match_length s1 0 in
   if Z.leb MIN_MATCH (ds_lookahead s) && Z.ltb 0 (ds_strstart s) then
     let w := ds_window s in
     let scan := ds_strstart s - 1 in
     let prev := arr_get w scan in
     let '(scan, ok) := rle_cmpk 3%nat w prev scan in
     if ok then
       let strend := ds_strstart s + MAX_MATCH in
       let scan := rle_cmp_loop 33%nat w prev scan strend in
       let s := set_match_length s (MAX_MATCH - (strend - scan)) in
       if Z.ltb (ds_lookahead s) (ds_match_length s) then set_match_length s (ds_lookahead s) else s
     else s
   else s) = r_scan_st s1.
Proof.
  intros s1. cbv zeta. unfold r_scan_st, r_ml, r_ok3, r_scanv. dsred.
  destruct (MIN_MATCH <=? ds_lookahead s1); cbn [andb]; [| reflexivity].
  destruct (0 <? ds_strstart s1); cbn [andb]; [| reflexivity].
  destruct (rle_cmpk 3 (ds_window s1) (arr_get (ds_window s1) (ds_strstart s1 - 1)) (ds_strstart s1 - 1)) as [scan ok].
  cbn [fst snd]. destruct ok; [| reflexivity]. dsred.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The two tallies, in store order                                     *)
(* ------------------------------------------------------------------ *)

(* the literal window[strstart]: the three sym_buf bytes (0, 0, c), dyn_ltree[c].Freq++ (match_length untouched) *)
Definition rlit0 (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let c := arr_get (ds_window X) (ds_strstart X) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))) in
  set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))).

(* then strstart++ and lookahead--, in that store order *)
Definition rlit_st (X : deflate_state) : deflate_state :=
  set_lookahead (set_strstart (rlit0 X) (ds_strstart X + 1)) (ds_lookahead X - 1).

Lemma rlit0_eq : forall X,
  tr_tally_lit X (arr_get (ds_window X) (ds_strstart X)) = (rlit0 X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  intros X. unfold tr_tally_lit. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  f_equal; [| dsred; f_equal; lia].
  unfold rlit0. cbv zeta. dsred.
  replace (ds_sym_next X + 1 + 1) with (ds_sym_next X + 2) by lia.
  replace (ds_sym_next X + 2 + 1) with (ds_sym_next X + 3) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 1)) with (ds_lit_bufsize X + ds_sym_next X + 1) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 2)) with (ds_lit_bufsize X + ds_sym_next X + 2) by lia.
  reflexivity.
Qed.

(* the model's literal arm, as one equation *)
Lemma rlit_body_eq : forall X,
  (let '(s, bflush) := tr_tally_lit X (arr_get (ds_window X) (ds_strstart X)) in
   let s := set_lookahead s (ds_lookahead s - 1) in
   let s := set_strstart s (ds_strstart s + 1) in
   (s, bflush)) = (rlit_st X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  intros X. rewrite rlit0_eq.
  assert (E1 : ds_lookahead (rlit0 X) = ds_lookahead X) by (unfold rlit0; dsred; reflexivity).
  assert (E3 : ds_strstart (rlit0 X) = ds_strstart X) by (unfold rlit0; dsred; reflexivity).
  (*     (             ): rlit0 X is generalized BEFORE the reductions, so the kernel never meets its body at Qed *)
  unfold rlit_st. revert E1 E3. generalize (rlit0 X). intros Y E1 E3.
  cbv beta iota zeta. dsred. rewrite E1, E3. reflexivity.
Qed.

(* the match (distance 1, length match_length): sym_buf (1, 0, ml - 3), dyn_ltree[length_code[ml - 3] + 257].Freq++,
   dyn_dtree[d_code 0].Freq++ *)
Definition rdist0 (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let len := wrap8 (ds_match_length X - 3) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 1)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 len)) in
  let code := arr_get length_code_a len + 257 in
  let X7 := set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) code (wrap16 (arr_get (ds_dyn_ltree_fc X) code + 1))) in
  let dc := d_code 0 in
  set_dyn_dtree_fc X7 (arr_set (ds_dyn_dtree_fc X) dc (wrap16 (arr_get (ds_dyn_dtree_fc X) dc + 1))).

(* then match_length := 0, strstart += ml, lookahead -= ml, in that store order *)
Definition rdist_st (X : deflate_state) : deflate_state :=
  set_lookahead (set_strstart (set_match_length (rdist0 X) 0) (ds_strstart X + ds_match_length X))
                (ds_lookahead X - ds_match_length X).

Lemma rdist0_eq : forall X,
  tr_tally_dist X 1 (ds_match_length X - MIN_MATCH) = (rdist0 X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflRle6u_M ()) [] "##xnp%1p%2p%3p'2g0000S10g001QS11g001nS12g002NQ10Q12O2S13g002nS14!s9%g003NS15g0050S16g006RS17g0080S18Q17Q!s+'f0g009QS19g00:dS1:g00;BS1;f0O1g00<bS1<g00=?S1=!s:&>_S1>f0O1O2S1?g00@<S1@g00AMS1Ag00B_S1Bg00C=S1CO1O1S1DO1S1EO4O2S1FQ1<Q1>Q1FO1Q1BQ!sJ$!u@$GQ19Q1:Q1;Q1GO1!sN$=!s1&>!s-$O2Q!t9$CbQ1DQ!t4$DBS1HQ!s%&!t=$O1S1I!tm%JO1S1K!tF%L!tF'L!tF3M!tF-M!tF,M!tF&M!tF&!tI%DgS1Ng00EDS1Of0!sr$g00FeS1P!tO&S1QO2O1S1RO1S1S!tM%T!tM'T!tM3U!tM%g00GJS1VQ1UO1S1W!sV$<g00HkS1X!sG%J>S1YQ1RO3S1Z!sl$H!s%1I!uw%O1S1[!s,%\O2!t=,S1]Q1A!t$$X!uh$WQ1]O3!t^-1!t|%^!tb+K]S1_Q1^O1S1`g00M>S1a!sk$N!wJ%!s`,1S1b!t,1`Q1b!t,7cO3Q!zo-NVS1d!yi$3g00OjS1e!vI$c!z/$PGS1f!s3$O2S1gQ1e!vi%!wC%QO2S1hQ1f!zQ'iQ11!t$%Q13pB1!|S$j!t=+O2S1kQ1kQ1cQ!tC%g00QcS1l!sF$j!sX%Q1kO2!uw%R=S1mg00R]S1n!sT$SIS1oQ!s3'iS1pQ1:f!tK$qg00TGS1rQ1:!sE$TeS1sg00UIS1t!s;'V4S1ug00VSS1vQ1vg00W3S1wg00WSS1x!tG%X>S1y!s1&aS1z!vp$CO2S1{g00YDS1|!s9$B!{a,S1}O2S1~O3S20g00YgS21Q!sl$!s+'{Q!s],!y&%22O3Q22O3S23O4g00ZNS24O7g00ZnQ!u+&Q1wO2S25g00[Pf0f2Q1l!x'%\BS26O!s0$bS27!s;%]<f0f2O2Q26O3dg00]h!u@%^GS28f1O3O4S29i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123Q1:Q27!uB$<f0Q!uq$2:!|E%f0!uW/;!s3/<O3pB1123f0Q1>f!|<%2=i247__arith!t;$4!t&+!z%+!t/$>!t/%!s;+!t#,?!s3/@!{1$^eS2A!sl,1!sl+B!u3'0Q15Q16!#7<-!#7B%2!#4D'f2!#4C&!s0%>f2!t3%CQ1EO4S2DO2!t0&2!ta1EO!sl'2D!sh-2EO2S2FQ1KO4S2GO2f0!sO,G!sO,!s=%@!s%$NQ1O!t,%!#53$2HO1S2IO4O2Q2;!se+1V!t|+!~d+YQ2HO3S2JQ!#4<12K!#350!sb%2K!#394!t+'_!t+%!#3m1!s<'!s^7!v|%8!w#2f2Q!v;-!w%&2C!u`$!sh&1S2LO4S2M!v{1!x,$N!vM,MQ1<!s`$!uL,OQ1@Q28O1O4S2P!se1QO2S2Q!se,P!se'}O2Q!vm&!vh32J!t+$PQ!#7z%2RO2S2S!vZ8S!vZDa!ti$!v_8!sA%!sh5O3i251z!},$5!sW$mQ1nO1Q!#5]%Q1qQ!#5I%Q1s!#39+uQ1v!s%$wQ1x!s^$!#421QO2O3S2TQ!#4T'20Q22O3O4Q24O7Q25Q29!~|%!~p%!~g%!~_9!vz$U!vP$!#56,!~M12O1O1!~?61!wc&!sd$B!sd/Q!}x%2QQ!}iD3!yf,3!{k&=!s0%>f3!y2%V!}i&W!y,+!sF$!yS,X!y2,W!sh-2XO2S2Y!}i&Z!sd1!zR$[!s_,Z!s_/[O2S2\!}}03O!}},]O1S2^O4!~c01V!u7+!}|/]O3S2_!}|4`!zH3!tF$`!zH?!t+$!}|4!s<%!}|N3Q!vN-!w<&2VQ!}o%aO2Q!v4/a!xJ$V!u0/b!}`/c!vs1QO2!sb,c!sb'!w1$dQ!vP%!vL42_Q!}S%e!v18e!v1D!}S9!sA-!}S7!}N-!}Q4g00_!#9x$pQ1:f2O2f!s:$_!}Y$O4S2f!}qP!}w+!#?u$H!vi+gO3S2h!}s$!~+,1{!~5'g!~5%!~7Ii264__x!s4%6!uO&!}d,<f0f!tB$i!v&,!~a&<f!#H'/!~Z'!s+$6!~`%!vk$!|&$O2!~g02OQ2F!~N,bQ!~ND4!z8,4!|=&=!s0%>f4!v5%j!~N&k!ys+!sF$!zA,l!y{,kf0!~>&m!sT1!z3$n!sO,m!t9-2nO2S2o!~>04O!~>,pO1S2q!z%%!sx,QO2S2r!{$/!u7'!~N/pO3S2s!~N4t!{C3!tV$t!{C?!t+$!~N4!s<%!~NN4Q!vN-!w<&2j!~N&uO2Q!vD/u!}H$j!y:/!~K,vO2Q!uw-2v!sS'!w2$wQ!vQ'!v=22s!~?&x!uz8x!uzD!~?9!sA-!~?SQ!}wQ2hQ1~!}Y;1~!}YL!}Q92i!#@W$!}C-}!}>;!uj$!{&$!}>3dQ2\!}>,wQ!}>D5!y$,5!{,&=!s0%>f5!zr%y!}>&z!{n+!sF$!{;,{!xz,z!uA$y!sD/|!}O&}!se1!yC$~!s`,}f0!}?05O!}?+30O1S31!}?-!sC'S32!z$/!u8'!}?-30O3S33!}?334!zC35O1Q34!zC?!t+$!}?4!s<%!}?N5Q!vO-!w=&2y!}?%35O2Q!v4-35Q2|!}2-36O2Q!uj-36!w6'}O2Q3!u#0!v,+33!}/%37!uj87!ujD!}/9!sA-!sh5S38!}20!#Fsh2RO!#;j0!#G:1\O!#T>&!#G'V2R!yv&!}8$!yF0!#G/,33!#G'12x!#7g$!}&%37Q!}&D6!xk,6!zp&=!s0%>f6!z]%9!}&%3:!{Y+!sF$!z~,!#PE+3:!xS$9!sD/<!}&%3=!se1}O2S3>!s`,=!s`'!s?$?!}606O!}6,@O1S3A!}6-!sC'S3B!z//6O1f0!y{3!s;$!yz?6!|f86!|fS6Q!v3-!vy&39!|f&CO2Q!up/CQ3<!|f/DO2Q!uB-3DQ3?Q!ui'!uU-!#3b0@O!|i'E!ul6Q3E!umD!|i96O!#:rGlQ10Q38O2Q34f0O6i271H!zZ$7Q2of0O6!s3'Y!s3-1<Q2N!s{,!s@11!#O8+!sG'!sQ8!{G&c!wT<0Q2?!wT/0O1Q1?!wT$O2S3FQ2!wT,1;Q3F!vz&!#[P,!wf,O2S3GQ1h!sX0G!sX,}O2Q!#gS$!ws,0!sE&Z!wh&H!wh30O1Q3H!wh?0!wh=0!whAS3IeQ3Ie!vF-!#e{%eO8Q11!sl$2!#ee%2@!}q/JO1!s>$hO1!#ep%!s,+!s]%:Q12!#e@&eQ1eQ3JQ1h!x|$!sD0!sJ+O2!s=$!#7%_23!#Ke'2T!#6[SQ2<!xE-2U!#6M&Q2=!#6I$O8!u6'!#hZ%O8!sc$2Q1gQ1i!vU%27Q1!#ir/`=S3KQ3KQ1Ug00aZS3L!x'%g00c5S3MQ1UQ3LO2S3NQ!#l,1!s8$!x%43S3Og00dNS3P!~i'MQ3OQ3PO2S3Q!#4V2!s8$!sl7R!wb$>Q3R!x-$!s-$O2O4!u5+!y#&Q1iO4S3SO3e!uV5eiS3TQ3TQ17g00gCS3UQ17Q!s+'!#D:$!sk$DO3S3V!}t%Q3VO!#p503W!s=$WO1Q1JO3S3X!sP'X!sP3Y!s=$YO1!#p8$3Z!sP'Z!sP3[Q3L!vs$<g00h`S3\Q!s:'!v/04S3]Q3P!vX$<Q3\Q!s5'!sL3^!vQ'^!vQ&^!vQ&3SO3S3_eQ3_!vC&g00j6!#hv+!#:P%!#nN$kNO2O3!s[$ei281X!zM$8o").
Qed.

(* projections through the setters rdist0 uses, each on an opaque state *)
Lemma la_sdt : forall Y a, ds_lookahead (set_dyn_dtree_fc Y a) = ds_lookahead Y. Proof. reflexivity. Qed.
Lemma la_slt : forall Y a, ds_lookahead (set_dyn_ltree_fc Y a) = ds_lookahead Y. Proof. reflexivity. Qed.
Lemma la_spb : forall Y a, ds_lookahead (set_pending_buf Y a) = ds_lookahead Y. Proof. reflexivity. Qed.
Lemma la_ssn : forall Y a, ds_lookahead (set_sym_next Y a) = ds_lookahead Y. Proof. reflexivity. Qed.
Lemma ml_sdt : forall Y a, ds_match_length (set_dyn_dtree_fc Y a) = ds_match_length Y. Proof. reflexivity. Qed.
Lemma ml_slt : forall Y a, ds_match_length (set_dyn_ltree_fc Y a) = ds_match_length Y. Proof. reflexivity. Qed.
Lemma ml_spb : forall Y a, ds_match_length (set_pending_buf Y a) = ds_match_length Y. Proof. reflexivity. Qed.
Lemma ml_ssn : forall Y a, ds_match_length (set_sym_next Y a) = ds_match_length Y. Proof. reflexivity. Qed.
Lemma str_sdt : forall Y a, ds_strstart (set_dyn_dtree_fc Y a) = ds_strstart Y. Proof. reflexivity. Qed.
Lemma str_slt : forall Y a, ds_strstart (set_dyn_ltree_fc Y a) = ds_strstart Y. Proof. reflexivity. Qed.
Lemma str_spb : forall Y a, ds_strstart (set_pending_buf Y a) = ds_strstart Y. Proof. reflexivity. Qed.
Lemma str_ssn : forall Y a, ds_strstart (set_sym_next Y a) = ds_strstart Y. Proof. reflexivity. Qed.
Lemma pr_str_sla : forall Y a, ds_strstart (set_lookahead Y a) = ds_strstart Y. Proof. reflexivity. Qed.
Lemma pr_ml_sla : forall Y a, ds_match_length (set_lookahead Y a) = ds_match_length Y. Proof. reflexivity. Qed.

Lemma set3_comm : forall Y a b,
  set_match_length (set_strstart (set_lookahead Y a) b) 0 = set_lookahead (set_strstart (set_match_length Y 0) b) a.
Proof. reflexivity. Qed.

Lemma rdist0_la : forall X, ds_lookahead (rdist0 X) = ds_lookahead X.
Proof. intros X. unfold rdist0. cbv zeta. repeat first [rewrite la_sdt | rewrite la_slt | rewrite la_spb | rewrite la_ssn]. reflexivity. Qed.
Lemma rdist0_ml : forall X, ds_match_length (rdist0 X) = ds_match_length X.
Proof. intros X. unfold rdist0. cbv zeta. repeat first [rewrite ml_sdt | rewrite ml_slt | rewrite ml_spb | rewrite ml_ssn]. reflexivity. Qed.
Lemma rdist0_str : forall X, ds_strstart (rdist0 X) = ds_strstart X.
Proof. intros X. unfold rdist0. cbv zeta. repeat first [rewrite str_sdt | rewrite str_slt | rewrite str_spb | rewrite str_ssn]. reflexivity. Qed.

(* the model's match arm, as one equation *)
Lemma rdist_body_eq : forall X,
  (let '(s, bflush) := tr_tally_dist X 1 (ds_match_length X - MIN_MATCH) in
   let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
   let s := set_strstart s (ds_strstart s + ds_match_length s) in
   let s := set_match_length s 0 in
   (s, bflush)) = (rdist_st X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  (* no conversion may meet rdist0's body: a reflexivity / cbn over projections of rdist0 X makes the kernel compare
     records field by field through the table lookups, for minutes. Rewrite with the projection lemmas instead. *)
  intros X. rewrite rdist0_eq. cbv beta iota zeta.
  rewrite pr_str_sla, pr_ml_sla, (rdist0_la X), (rdist0_ml X), (rdist0_str X). unfold rdist_st.
  (* the setter reorder as a separate lemma: after `generalize (rdist0 X); reflexivity` the kernel still checks
     (fun Y => eq_refl) (rdist0 X) with rdist0 X substituted *)
  rewrite set3_comm. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The body, split at the binary's block boundaries                    *)
(* ------------------------------------------------------------------ *)

Definition r_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if ds_lookahead s <=? MAX_MATCH then
    let s1 := fill_window s in
    if (ds_lookahead s1 <=? MAX_MATCH) && (flush =? 0) then (s1, Some (LRet need_more))
    else if ds_lookahead s1 =? 0 then (s1, Some LBreak) else (s1, None)
  else (s, None).

(* flush after a tally when the symbol buffer filled *)
Definition r_bf (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  if bflush then
    match snd (flush_block s 0) with
    | Some bs => (fst (flush_block s 0), LRet bs)
    | None => (fst (flush_block s 0), LCont)
    end
  else (s, LCont).

Definition r_rest (s1 : deflate_state) : deflate_state * loop_out :=
  let s2 := r_scan_st s1 in
  if MIN_MATCH <=? ds_match_length s2 then r_bf (rdist_st s2) (ds_sym_next s2 + 3 =? ds_sym_end s2)
  else r_bf (rlit_st s2) (ds_sym_next s2 + 3 =? ds_sym_end s2).

Definition r_body (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  match snd (r_fill s flush) with Some o => (fst (r_fill s flush), o) | None => r_rest (fst (r_fill s flush)) end.

Lemma r_bf_eq : forall s (b : bool),
  (if b then let '(s, r) := flush_block s 0 in match r with Some bs => (s, LRet bs) | None => (s, LCont) end
   else (s, LCont)) = r_bf s b.
Proof. intros s [|]; unfold r_bf; [| reflexivity]. destruct (flush_block s 0) as [s' [bs|]]; reflexivity. Qed.

Lemma r_rest_eq : forall s1,
  (let s := set_match_length s1 0 in
   let s :=
     if Z.leb MIN_MATCH (ds_lookahead s) && Z.ltb 0 (ds_strstart s) then
       let w := ds_window s in
       let scan := ds_strstart s - 1 in
       let prev := arr_get w scan in
       let '(scan, ok) := rle_cmpk 3%nat w prev scan in
       if ok then
         let strend := ds_strstart s + MAX_MATCH in
         let scan := rle_cmp_loop 33%nat w prev scan strend in
         let s := set_match_length s (MAX_MATCH - (strend - scan)) in
         if Z.ltb (ds_lookahead s) (ds_match_length s) then set_match_length s (ds_lookahead s) else s
       else s
     else s in
   let '(s, bflush) :=
     if Z.leb MIN_MATCH (ds_match_length s) then
       let '(s, bflush) := tr_tally_dist s 1 (ds_match_length s - MIN_MATCH) in
       let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
       let s := set_strstart s (ds_strstart s + ds_match_length s) in
       let s := set_match_length s 0 in
       (s, bflush)
     else
       let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
       let s := set_lookahead s (ds_lookahead s - 1) in
       let s := set_strstart s (ds_strstart s + 1) in
       (s, bflush) in
   if bflush then
     let '(s, r) := flush_block s 0 in
     match r with Some bs => (s, LRet bs) | None => (s, LCont) end
   else (s, LCont)) = r_rest s1.
Proof.
  intros s1. pose proof (r_scan_eq s1) as E. cbv zeta in E |- *. rewrite E. unfold r_rest.
  generalize (r_scan_st s1). intros s2.
  destruct (MIN_MATCH <=? ds_match_length s2).
  - pose proof (rdist_body_eq s2) as E2. cbv zeta in E2. rewrite E2. exact (r_bf_eq _ _).
  - pose proof (rlit_body_eq s2) as E2. cbv zeta in E2. rewrite E2. exact (r_bf_eq _ _).
Qed.

Lemma r_body_eq : forall s flush, deflate_rle_body s flush = r_body s flush.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflRle6u_M ()) [] "##Xtp%1p%2p'2g0000S10g00:dS11g00liS12g00mFS13f1O1g00ndS14O2g001nS15Q15g00\bS16g002NS17Q10g010?S18O2S19Q!s9'1YS1:Q18O1Q19Q15!s?%Q!s:&O2S1;f0!s>$;g012;S1<Q12Q13g012YS1=f3O1O1S1>Q!tQ&OjS1?f2g00^GS1@O2!s<$2nS1A!t$-Q!s`%g0143S1BQ18g014US1Cg015o!tI%DO4S1E!tL%Q1?Q1>Q1@O2S1FQ!ss7Q!sn'7KO2S1GO4Q!tB:8eS1H!uX%4n010!s#$20000!s41!sf1f3Q!s\+S1I!sQ-100S1J!sN%Q19f!s_+8f2f0O4!vt'5!w'15O2S1KQ!x>$kNS1Lg00EDS1M!sJ$0Q!w2&L!w5%9GS1Nf1!uy&OO1O2g01:iS1PQ1@g01;FS1QQ1OO1S1RO2O2!t6$1!ss%g01<cS1Sg01>;S1TQ!s%$g01>ZO1!x1%Ug01?9S1V!sj&Wg00HkS1X!sk$Wg00DgS1YQ1Rg00B_S1Zg00C=S1[!wu%\O3Q1\O4!t?%!yM&0Q1PQ13Q1NQ1Nf3!u4&]Q1YQ14Q1Yg00<bS1^Q1QQ1]O1S1_!y`$S1`g01@TS1aQ!t|'!s%vU!us%!s$YS1bQ1V!u,&cQ!vG&c!uR$_Q1ZQ!v8%O3f1Q1`O5O2O2O2S1dO1S1eQ1MQ1dO1O2!v;$dQ1eO2Q1d!yn01Q1]i202okn0112!z,+i211xi224scann2001121000121122120Q1O!z_3fO1S1g!y,&!wd%Kg00j6S1hQ1f!u#'!u5$gQ1LO2O3!{/'5Q1Ng01B0S1ig01CNS1jf!sQ%3f1O1Q1Mf1!uc$2S1kQ!x>&k!s?$!s-$!zN%@O!{v$S1li231si246bflush!u900123124!tv11DmS1m!tv$!w-%VQ1fO1!t6$fO1O3O2!t{-iQ!tn3!wT+2S1n!to'n!s@1!tj%o!t[7!w\35!~F&!#6,%g01FDS1pO1Q19g01G`!}`&!~s$p!~s3Q1Cf0O1!#4P+8f1g01I;O4S1qi251ri262bsn10112500021012600!tk65Q1q!y5$4!#4g&S1r!u;7i275earlyi281o!t&%7!t&'801S1s!yb33127!#5/'g01JUS1t!#6S/J!y<,8g01K2S1u!sG05Q1;f!s-&!#5&&3Q1=f4!|S%v!~O$Q1?!~}&!x7,!#7^+4O1Q!#8^$w!#8^,v!w%&!sT8GO4S1x!sC:!#7n+y!#8A0S1z!#8R?4Q!#906100O3f0O4g01KOS1{Q!uz2JO3O1!w7%1!w7$1!w7$O3f0!v102O!zk$!v-&1!v-+5!s%$6Q!#=Q&Q!#=L1;f0Q1wQ!u33S1|Q!xBBQ!x=2|!x=-Q!x8:!vq35!wd&!wa-3!s>&O1!wj:5!wj+}!sC:!wj,~!#=;>!w?%Q!w:5|!w:=g00QcS20!uv$!v#:E!v#>w!tC<E!tC3!|h$0O2Q1F!x5J}Q!ug3S21!x5R21!x5V6!wY&!s@:!#Ah8!v$;21!v$:3f0Q!w@Ax!u2>}!w@<x!w@;g01LcS22!#3y'!wH1!#Bs'K!#BL&!#B^5Q1N!#3B'@O2S23!#=O$PQ1@Q1QQ23O1S24!#BT2Q1SQ1UQ1V!sG&5!#:[%25Q1YQ24!#9s+S26O3Q26!#Au>!wP+!tP$7!#Az'!#:l%27O1S28!#Au$29Q1aQ!#@/$!s?%:!tJ':!tJ$8!#@/129!#@/'2;O1S2<Q1MQ2;!#@/&2;Q2<O2Q2;!#;Q127!#@%0!#?t723!#?t12=O1S2>!#?t0Q1hQ2=!#?o-2>!#?o'l!#>bBQ1m!sd$!#>]&2=O1!v6$=!#>]&!#=pG!#<$7!zj<y!zj>~!zj<y!|&;ei291b!vo$901!ta%pB2129!s:7Q22f2!{6[f!#Bn$S2?!{12?O1S2@!{1>!sG$A!ye'A!wn$@!{1/BO3Q2B!#J$?4!tK&C!{+4CO1S2D!{+&E!{+-!s?$F!tE'F!tE$D!{+3E!{+,GO1S2H!{+$G!{++GQ2HO2Q2G!{+3C!{+G?!{+3IO1S2J!{+6I!{+0J!{+RI!{+-I!{+&I!{+~!#@q/2!#<i,2K!{F>I!#8J;K!{F<!{,8!z~$g01N:f1f!#7X$OZ!s1%!{y$:5flushpB012:!s+$3o").
Qed.

Lemma rloop_step : forall f s flush,
  deflate_rle_loop (S f) s flush
  = match snd (r_body s flush) with
    | LCont => deflate_rle_loop f (fst (r_body s flush)) flush
    | LBreak => (fst (r_body s flush), None)
    | LRet bs => (fst (r_body s flush), Some bs)
    end.
Proof. intros f s flush. cbn [deflate_rle_loop]. rewrite r_body_eq. destruct (r_body s flush) as [s' o]. reflexivity. Qed.

Lemma deflate_rle_eq : forall s flush,
  deflate_rle s flush
  = match snd (deflate_rle_loop (lz_fuel s) s flush) with
    | Some bs => (fst (deflate_rle_loop (lz_fuel s) s flush), bs)
    | None => deflate_tail (set_insert (fst (deflate_rle_loop (lz_fuel s) s flush)) 0) flush
    end.
Proof. intros s flush. unfold deflate_rle. destruct (deflate_rle_loop _ _ _) as [s1 [bs|]]; reflexivity. Qed.

Lemma r_fill_hi : forall s flush, MAX_MATCH < ds_lookahead s -> r_fill s flush = (s, None).
Proof. intros s flush H. unfold r_fill. destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH); [lia | reflexivity]. Qed.

Lemma r_fill_lo : forall s flush, ds_lookahead s <= MAX_MATCH ->
  r_fill s flush = (fill_window s,
                    if (ds_lookahead (fill_window s) <=? MAX_MATCH) && (flush =? 0) then Some (LRet need_more)
                    else if ds_lookahead (fill_window s) =? 0 then Some LBreak else None).
Proof.
  intros s flush H. unfold r_fill. destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH); [| lia].
  destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Safety                                                              *)
(* ------------------------------------------------------------------ *)

Section P.
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Variables (ws hs : Z).
  Local Abbreviation flush_ok := (flush_ok6 FBSAFE).

  (* after the fill (lookahead > 0); when the scan runs it reads window[strstart - 1 .. strstart + 258] *)
  Definition rrest_ok (s1 : deflate_state) : Prop :=
    0 <= ds_strstart s1 /\ 1 <= ds_lookahead s1 /\ ds_strstart s1 + ds_lookahead s1 <= 2 * ws
    /\ (MIN_MATCH <= ds_lookahead s1 -> 0 < ds_strstart s1 -> ds_strstart s1 + MAX_MATCH < 2 * ws)
    /\ 0 <= ds_sym_next s1 /\ ds_sym_next s1 + 3 <= 3 * ds_lit_bufsize s1 /\ 0 <= ds_sym_end s1 < 2 ^ 18
    /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window s1) j < 256)
    /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s1) i < 65536)
    /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc s1) i < 65536)
    /\ let s2 := r_scan_st s1 in
       (ds_sym_next s2 + 3 = ds_sym_end s2 ->
        flush_ok (if MIN_MATCH <=? ds_match_length s2 then rdist_st s2 else rlit_st s2) 0).

  Definition rstep_ok (s : deflate_state) (flush : Z) : Prop :=
    0 <= ds_lookahead s <= 2 * ws
    /\ (ds_lookahead s <= MAX_MATCH -> fw_wf ws hs s /\ rb_wrap (ds_wrap s) /\ BSI s)
    /\ 0 <= ds_lookahead (fst (r_fill s flush)) <= 2 * ws /\ 0 <= ds_strstart (fst (r_fill s flush)) <= 2 * ws
    /\ (snd (r_fill s flush) = None -> rrest_ok (fst (r_fill s flush))).

  Fixpoint rloop_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
    match fuel with
    | O => False
    | S f => rstep_ok s flush
             /\ match snd (r_body s flush) with
                | LCont => rloop_ok f (fst (r_body s flush)) flush
                | _ => True
                end
    end.

  Lemma rloop_ok_S : forall f s flush,
    rloop_ok (S f) s flush
    = (rstep_ok s flush /\ match snd (r_body s flush) with LCont => rloop_ok f (fst (r_body s flush)) flush | _ => True end).
  Proof. reflexivity. Qed.
End P.

(* the tail is deflate_huff's (insert := 0, then the last flush): htail_ok of DeflHuff6u_M *)
Definition rle_safe6u (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop) (ds : deflate_state) (flush : Z) : Prop :=
  rloop_ok FBSAFE (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_rle_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => htail_ok FBSAFE (fst (deflate_rle_loop (lz_fuel ds) ds flush)) flush
     end.

End FXG.
