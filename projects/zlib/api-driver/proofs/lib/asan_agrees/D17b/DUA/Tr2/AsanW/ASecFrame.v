(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase ARep ARepFrame ALayout AHeapP ASecFacts ASec ARepExt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import FrameShA.   (* r2 ARepFrame imports shad_div from FrameShA (   ) instead of defining it *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ASecFrame () := KReplay.lz_vm "##oTI47Corelib7Numbers7BinNums1Z00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW6AHeapP7sec_wf1K9!s{USpec8AsanCtrl6achunk02!u3,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC!tOZ9AsanEmbed4shad!t1>t!sB<3ad!s_=3divK!wW?2!sD=8positive!sKI3!xIp6aknown!wV82eq!wU>6modulo!ul@1!tzi5ABase4ablk!xpV3Lib8RunConst4ATOPC!{-c<sec_map_size!w{G!v#p7AREQMAX!w{29Datatypes4bool00!u]d:is_primaryK!t:A2!zSp9sec_clear!zV85False00!zs9or!#5Tj!z5'l_t!swo6al_ctx!syi7ALayout6al_res!tvo<al_ptr_array!t#o8al_nod!t|q8al_store!|xpal_fake!wrq7al_dtl!uuj9ASecFacts!|E$facts!~XV6Common7RunDraw:atop_rangeC4!#8P%9micromega9SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW1!#3c<list01I!sw5:ZM!s1';!#:7$!u]$!~s4!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t8J3!sm<6option02!wn<8B!up&!sH6!{C-CZ!sT$Checker_soundK!#C3:1!#=<A1!t:A=!t:0C!{5<4find!#?Cc7rz_size!#Bkdrounded!st%!#Hp;mul!t9d;nee!t8+!wL78eq_ind_r!#9$p=al!s-$_space!#={r!s{$_beg!wQeK_SPACE_SIZE!std=!st'EXTRA!z/eK_ALIGN!y9=pow!w~q8ao!wyo!s}'9ao_res_hi!s~q4ao!#Fij!sy-bj!#H]osclr!swpi!swl!#H[+o!#IXt8aobj_img!#F_oAIMG_HI!uvu!#KSk!|Z/!#JTm!}Y0!#JVl!#IZ+o!#JXwo!#JXm!wu/ptr!#YQb9ATOP_al16!#6`;7div_mod!#<&73no!#_d<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#KjA!#J:6!#Kj:3!#E4C5Psatz06!sOK4!#Fq=3Pol!#DH-!#`55!t_L!#G^<3nat!sEC1!vBN!vnO!#KtF7!#IHH!#KLE3!sIE5!{F86!#DJ$!#i:d6ASHOFFC;!~ca8FrameShA8shad_div!xuK5!sOK7!w`F3!sJF6".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma su_disjoint : forall L W A k,
  sec_untouched L W -> Forall (fun iv => fst iv < snd iv) W -> 0 < k ->
  (forall a, A <= a < A + k -> aknown L a -> False) ->
  disjoint_from W A k.
Proof.
  intros L W A k SU NE Hk CL. induction W as [|[lo hi] W IH]; cbn; [exact I|].
  inversion SU as [|x l Hx Hl]; subst. inversion NE as [|x' l' Hn Hnl]; subst. split; [| apply IH; [exact Hl| exact Hnl]].
  cbn [fst snd] in Hx, Hn.
  destruct (Z_lt_le_dec lo (A + k)) as [L1|L1]; [| left; lia].
  destruct (Z_lt_le_dec A hi) as [L2|L2]; [| right; lia].
  exfalso. apply (CL (Z.max A lo)); [lia|]. apply Hx. lia.
Qed.

Lemma sec_untouched_filter : forall L W, sec_untouched L W -> sec_untouched L (List.filter nonempty W).
Proof. intros L W SU. unfold sec_untouched in *. rewrite Forall_forall in SU |- *. intros iv Hin. apply SU. apply List.filter_In in Hin. tauto. Qed.
Lemma nonempty_filter : forall W, Forall (fun iv : Z * Z => fst iv < snd iv) (List.filter nonempty W).
Proof. intros W. rewrite Forall_forall. intros [lo hi] Hin. apply List.filter_In in Hin. destruct Hin as [_ NE]. unfold nonempty in NE. cbn [fst snd] in *. apply Z.ltb_lt. exact NE. Qed.

Section Geo.
Variable L : alayout.
Hypothesis ALO : alayout_ok L.

(* [comment removed for export] *)
Local Ltac layout :=
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & _); pose proof (ao_space L ALO) as RSP; pose proof (ao_res_hi L ALO) as ORH;
  pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & OTi);
  let OC := fresh in pose proof (ao_ctx L ALO) as OC; pose proof (aobj_img _ _ OC ltac:(lia)) as OCI; destruct OC as (_ & OC1 & OC2 & OCs & _);
  pose proof (ao_res L ALO) as (_ & OR1 & OR2 & _ & _);
  let ON := fresh in pose proof (ao_nodes L ALO) as ON; pose proof (aobj_img _ _ ON ltac:(lia)) as ONI; destruct ON as (_ & ON1 & ON2 & ONs & _);
  let OS := fresh in pose proof (ao_store L ALO) as OS; pose proof (aobj_img _ _ OS ltac:(lia)) as OSI; destruct OS as (_ & OS1 & OS2 & OSs & _);
  let OFK := fresh in pose proof (ao_fake L ALO) as OFK; pose proof (aobj_img _ _ OFK ltac:(lia)) as OFI; destruct OFK as (OF0 & OF1 & OF2 & OFs & _);
  pose proof (ao_dtls L ALO) as (_ & OD1 & OD2 & ODs & ODi);
  let OP := fresh in pose proof (ao_ptr L ALO) as OP; pose proof (aobj_img _ _ OP ltac:(lia)) as OPI; destruct OP as (_ & OP1 & OP2 & OPs & _);
  pose proof atop_range as ATR; pose proof ATOP_al16 as ATA;
  unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in SP2, SP3; change (2^37) with 137438953472 in SP2;
  unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in *.

(* [comment removed for export] *)
Lemma clear_inst : forall a, AINSTANCE + 72 <= a < AINSTANCE + 728 -> aknown L a -> False.
Proof.
  intros a Ha K. layout.
  unfold aknown, KLS, AIMG_HI, AIMG_LO, AINSTANCE in *. rewrite !shad_div in K. unfold ASHOFF in K.
  destruct K as [K|[K|[K|[K|K]]]].
  - clear -K Ha SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha OF1 SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Ha OTi OCI OR1 ORH ONI OSI OFI ODi ATR ATA SP1 SP2. lia.
Qed.

(* [comment removed for export] *)
Lemma clear_ptr : forall a, al_ptr_array L <= a < al_ptr_array L + 8388608 -> aknown L a -> False.
Proof.
  intros a Ha K. layout.
  pose proof (ad_t_ptr L ALO) as X1. pose proof (ad_ctx_ptr L ALO) as X2. pose proof (ad_ptr_res L ALO) as X3. pose proof (ad_nodes_ptr L ALO) as X4.
  pose proof (ad_store_ptr L ALO) as X5. pose proof (ad_fake_ptr L ALO) as X6. pose proof (ad_dtls_ptr L ALO) as X7.
  unfold adisj, aknown, KLS, AIMG_HI, AIMG_LO, AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA in *. rewrite !shad_div in K. unfold ASHOFF in K.
  destruct K as [K|[K|[K|[K|K]]]].
  - clear -K Ha OPI OPs SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha SP1 OPs OP2 ATR SP2. Z.div_mod_to_equations. lia.
  - (* [comment removed for export] *)
    clear -K Ha OF1 OF2 OPs ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Ha OPs OP2 ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Ha OP2 X1 X2 X3 X4 X5 X6 X7 RSP SP1 SP2 ATR ATA. lia.
Qed.

(* [comment removed for export] *)
Lemma clear_chunk : forall mb ms n a, sec_wf1 L (CSec mb ms n) -> mb <= a < mb + ms -> aknown L a -> False.
Proof.
  intros mb ms n a WF1 Ha K. cbn [sec_wf1] in WF1. destruct WF1 as (G1 & G2 & G3 & G4 & G5 & G6 & (Qt & Qc & Qr & Qp & Qn & Qs & Qf & Qd)).
  layout. unfold ablk in G2.
  unfold aknown, KLS, AIMG_HI, AIMG_LO, AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA in *. rewrite !shad_div in K. unfold ASHOFF in K.
  destruct K as [K|[K|[K|[K|K]]]].
  - clear -K Ha G2 SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha SP1 G2 G3 ATR SP2. Z.div_mod_to_equations. lia.
  - clear -K Ha OF1 OF2 G2 G3 ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Ha G2 G3 ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Ha G3 Qt Qc Qr Qn Qs Qf Qd RSP SP1 SP2 ATR ATA. lia.
Qed.

(* [comment removed for export] *)
Lemma clear_chunk_shadow : forall mb ms n a, sec_wf1 L (CSec mb ms n) -> shad mb <= a < shad mb + ms / 8 -> aknown L a -> False.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASecFrame ()) [] "#/ZNp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10Q!s%'g000Np,2rcp,1Lg001cf3f2f1O3O3g002mS11g003HS12g003dS13f4O1f1O2g004kS14f1g005GS15Q!sC%g005dS16f3g006AS17g006_S18Q!s%$g007DS19O1O1S1:O1S1;O1S1<O2!s$%g007i!te+f2O3Q!tU$9=S1=!u,%9WS1>f6Q17Q!s}'!s%7!s~$?O1!s$'S1@!s,%AO1S1BO1S1C!t>$:7S1D!t6':US1E!tN$f6Q15f6f5O2S1F!sF$Q12Q1Fg00;fS1G!sL$O1O2!s@$=Q10f5g00<kS1Hf4O1!sY&1Q14!tzC8g00>9S1IQ!s%0!vE&JO1S1K!s2%L!uG,!s$/S1Mf4O2Q12f4g00>^S1NO2!ti'g00@2S1Og00@RS1P!wp&A^S1Q!x[$B>S1R!w7$6f5O3!wS'!v=$CUS1Sf2!uX%Q1>f8Q1CO2Q!vR&Q!vM'9Q15f9f8O2S1T!vM,TQ!vH88Q1Hf7!vC2Mf7!u:%7Q!u5/Q1OQ1Pf7O1Q1QO3Q!ty&9f8!ty/!tZ/:Q15f:f9O2S1U!tZ,U!tZ99Q1Hf8!tZ48!tZ%8!tZ78!tZ2:f9!tZ,Q1Sf0!tZ+<Q15f<f;O2!tW,5f=f<O2!t]9<Q1Hf;!t]4;!t]%;!t]7;!t]2=f<!t]/!tC'>f=!tC;=Q1Hf<!tC4!ts$2f<!tC7<!tC2>f=!tC'!ux&!tC$@f?!tC;@Q1Hf?!tC4!sV$2f?!tC7?!tC2Af@!tC,!s~'AQ1Hf@!s~4@!s~%@!s~7@!s~2BfA!s~%!uA&!s~$CQ1HfB!s~4!{t$2fC!s~7C!s~2EfD!s~'!sh-D!sh%D!sh7D!sh2FfEO3!tf+!sh'F!sh%F!sh7G!sh2IfH!sh%!sJ-H!sJ2JfIO3!ur,!sJ$J!sJ2MfLO!#65%D2S1V!x_&NfMO2S1Wg00DLS1Xp,1L!xf%2Q15Q!s7'Q1CO2S1Yf!u#,!sh%Wg00E]S1Z!s_3!s7&!#6K3BO1S1[!#5_&\O1S1]O2S1^!t%8G0S1_!t%3_!t%:!s%;I!s2:8Q1\!#7:+`!#7S8!s$1S1aO2S1b!t{8HES1c!t{3c!t{7!t:&S1dO1S1eO2S1f!sy8I^S1g!sy3g!sy-`O1S1hO2S1i!sg8K3S1j!sg3!s7&Q!tH%k!s_8LHS1l!s_3l!w@[I!s>4!s8%!#;{%mO1S1nO1S1oO!wHDp!s1,qO2S1r!u6'!u3,M\S1s!u33s!{10t!s\%!s$/!|P&!|%'PfOO2Q!{y2YfP!vK25fQfPO2S1uQ!{l2^fQ!sR2uQ!{42b!sI7!yZ1f!sI7!y&1i!sI7!xd1k!sI7!xN1r!sI'!sF+!va1t!sF%!vP1!u}-RfQO2S1v!u}5R!sR2v!u}5!sI6!u}3!sI6!u}3!sI6!u}3!sI6!u}3R!u}/v!u}5RO!yM?TfSO2!uz5T!vN4UfTO2S1w!v'5U!sR2w!v'5!sI6!v'3!sI6!v'3!sI6!v'3U!v'/w!v'5UO!y$=VfUO2S1x!uX5V!sR2x!uX5!sI6!uX3!sI6!uX3!sI6!uX3V!uX/x!uX5VO!x[=XfWO2!uU5X!v%4YfXO2S1y!u^5Y!sR2y!u^5!sI6!u^3!sI6!u^3Y!u^/y!u^5YO!x6;ZfYO2S1z!u35Z!sR2z!u35!sI6!u33!sI6!u33Z!u3/z!u35ZO!wi;\f[O2!u05\!u\4]f\O2S1{!u95]!sR2{!u95!sI6!u93]!u9/{!u95]!wD:^f]O2S1|!tf5^!sR2|!tf5!sI6!tf3^!tf/|!tf5^!vw:`f_O2!tc5`!u74af`O2S1}!tl5a!sR2}!tl5a!tl/}!tl5a!vR8bfaO2S1~!tA5b!sR2~!tA5b!tA/~!tA5b!v,8dfcO2!t>5d!tj4efdO2S20!tG5e!tG-20!tG5e!u`6ffeO2S21!st5f!st/1!st5f!u;6hfgO2!sq5h!v0/5fifhO2!sw5iO!#W'$O2fhg00PLS22!#PW%!u%$2!#DfK!s%DI!s%:!sA>IQ!t{$!#Dw+23O1S24!s2%5!s=,6O1!s$[S27!#SC0!#SR,!us~!us&IQ25O1S28!twE!s$AS29O2O2S2:g00QYS2;fk!#\6%2Q1DfkO2S2<!s3%!#Gu$2=!s4'>fm!s9$O2pB1000!s+%g00RJS2>fkQ1<O2Q!sd,<O2S2?!s4'6fm!s9$!sd1!#d3'S;S2@g00S[S2AO1g00TGS2BQ!s3'gS2C!sP%UES2DQ10f2O2f1g00UcS2EQ10O1O4g00VAS2F!s5$g00V_S2Gg00WCS2H!s;'WnS2Ig00XMS2JQ2Jg00XmS2Kg00YMS2LQ!sQ&Q2IQ!sG$Q!sB$Z1S2M!sB;US2N!tn%[@S2O!uN$M!|B$[cS2Pg00\JS2Q!s>$9O2S2R!t{$\mS2SO7Q!t#9Q!sz$Q2Rg00]MS2TQ!sh&!#Mv%2S2UO4Q2SO7S2VO7g00^4S2WQ2JO1Q!u?9!t9B!u0%7!t-&Q2TQ2R!t1&Q2VO7O8g00^V!si,KO2S2Xg00_8f0f2g00_jQ1Og00`DS2YO!#c8$!s6$df!w{$Q2YO3dg00aP!t;$Df1O3O4S2Zi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!#k#&!#Z7&0!{I$f0f1!#6f'2!u^'f!~/%f1f2!z^0123!s+$4f0Q1NflfUO3i257__arith!tS$5i266__sat7!s6$6i27!s6%8!s6$7i281H!s1$8fM!#]H%!t`$h!tU&!#jm%aoS2[fh!#3T%AO1S2\!sU&!sH&c8S2]fh!{%$dFS2^Q16Q15fh!sX$JO1S2_O2S2`!}?%!|{$!#^`'2fhQ!sd%!~J%!s2%Q2!#=j+!#g~%!s@'!sj%D!tQ1dcS2a!sE%5!sO+C!t6+!si%H!sG+!tp&Q!sZ'7Q!#7@$bO2!#3{%!s''!tw-!sW/!sE$H!u+,!t&-!sy,4O1S2c!#</,!u@'!sT'!#jE/!#:IOIQ1:O1S2d!#6<&e!#6U:f!tv8!#8fOIQ18!uD$!s$CS2gO2!s$7!ys,i!v%/2[fiO1Q!yf0Q2]!s;%!y\'iQ!yT%h!yT9i!sW&!yT+!sc$h!yT7i!yT8Q2a!s@%5!sJ+!yO5i!yO5!t6$!yGGi!yG-i!wO-!sz'!sq&!y?:i!y?6!xC%!sr3!wC9!#BL%!wC$k!wC2l!wC7l!wC/l!wC&i!wC9l!sW&!wC+!sc$i!wC7l!wC<l!wC+l!wC9l!wC5l!wCKl!wC-l!vO-!sz'!sq&!wC:l!wC<!sr3!wC;!w4-m!w47m!w4/m!w4&j!w49m!sW&!w4+!sc$j!w47m!w4<m!w4+m!w49m!w45m!w4Km!w4-m!v@-!sz'!sq&!w4:m!w4<!sr3!w47!#q?,Q2[fo!w47p!w4/p!w4&k!w49p!sW&!w4+!sc$k!w47p!w4<p!w4+p!w49p!w45p!w4Kp!w4-p!v@-!sz'!sq&!w4:p!w4<!sr3!w49!vu-q!vu/q!vu&l!vu9q!sW&!vu+!sc$l!vu7q!vu<q!vu+q!vu9q!vu5q!vuKq!vu-q!v%-!sz'!sq&!vu:q!vu<!sr3!vu5!{%0]fs!vu/s!vu$!vr9tQ2]ft!vr-t!ty$ft!sZ$!vy7t!vy<t!vy+t!vy9t!vy5t!vyKt!vy-t!v,-!sz'!sq&!vy:t!vy<!sr3!vy7!vK'uQ2]fu!vK-u!vK%u!vK<u!vK<u!vK+u!vK9u!vK5u!vKKu!vK-u!uW-!sz'!sq&!vK:u!vK<!sr3!vK3!#~x+2fwQ2]fw!vK-w!vK%w!vK<x!vK<x!vK+x!vK9x!vK5x!vKKx!vK-x!uW-!sz'!sq&!vK:x!vK<!sr3!vK5!uu1y!uu<y!uu+y!uu9y!uu5y!uuKy!uu-y!u%-!sz'!sq&!uu:y!uu<!sr3!uu1!#4^-!uu%{!uu<|!uu+|!uu9|!uu5|!uuK|!uu-|!u%-!sz'!sq&!uu:|!uu<!sr3!uu3!uV-}!uV+}!uV9}!uV5}!uVK}!uV-}!tb-!sz'!sq&!uV:}!uV<!sr3!uV/!#:'/ap+01@!uY'!s3+!u\4p+01A!u_4!s<'!ubG!sh+!ue%!s5&!tt'!t-/!s},!un9!sp1!uq2!s~:!uw1!uN1B!uN8B!uNNB!uN1B!tN1B!uN/B!uNAB!uN?!s~6!uN,!}j0!sF$D!uN8D!uNNE!uN1E!tN1E!uN/E!uNAE!uN?!s~6!uN/!te4F!te1F!se1F!te/F!teAF!te?!s~6!te'!#<9,!t:,H!te1H!se1H!te/H!teAI!te?I!s~1I!te0!sq4J!sq?J!sq1J!sq+!#8O1!sE%L!sq?M!sq1M!sq+g00f0S2m!zV,NO1!s3$!t+&f0!s|,i291zpB0129f1p+01OfzO6!sQ+!s8$!tR-!s|/O!s|&!te&!#eV'!tU&!s{/Pf{O6!sP+!s8$!sS$!s0$!u,-!$RE+p,3ALO!ul+!#q5SI!s%R[!#_zD!s$AS2ng00gjS2o!#vX&S2p!zp,15Q!s@'g00i!$R/$jQO!$H?/S2q!yh0!sX-k`S2rO2S2s!wP$S2t!t&'DQ!tA/uQ14!s^/li!v['9O1O!#c7$!ui%n!u1&!{/$S2vO2S2wO2S2x!{>%2pQ2x!zV%!s1&1Q2qQ2w!s:&!s1%1Q2tQ2v!s:&tQ2vg00mF!x7<!$CI-CO2!u2-!y3$!s4&!sN1!$&;%g00n]!t#62Q2n!$1=,g0105!sM4g011HS2y!s?$!$FY/3!}{1!$Fs-!w1&z!u3'C!$>P,S2{!s='Y!x21|Q11g012[S2}!$Gk12~g013lS30!s?231O2S32O2S33O2S34!vo&zQ34!w'${Q3!$I\%!s1&1Q2|Q3!#3?%!s1&1Q2~Q31!s:&~Q31g015=!vR5!u~+!$Hx']!vA$6RS35!sA4f0Q!#~K+2:Q2;p+024!vA&2Q1D!s6$O2S36Q!#yD,p+026!sL$!#xa12>!sg&<O2Q36Q!#y:,!sZ&!#y=4!tC%5!tC25O2!t@37!t@8;!yr,!|V$37Q2u!|N'r!sy'Q2s!s_1S38Q2@Q2AO1Q!#zJ%Q!#z%%Q!#yz%!#vmG]O2S39Q2TQ39!#vk'XQ2Z!#u_$!#uS$!#uJ$!tX$]!sY$f!s?%5!#s~$!#st&:!#t+$9!s6$:i2;7!s6$1!sS%;i2<2H!s2%<O5Q12g017iS3:!$?~/!{Y/Z!{Y43;!{Y-!s\+S3<!s='^!{Y03=!z:$}!yf02S3>Q30!s:3?O2S3@O2S3AO2S3BQ1Sf1Q3;Q3BQ11Q3<Q3A!{#%!s1&1Q3=Q3@!s:&!s1%1Q3>Q3?!s:&>Q3?g019!{O?!#3S'a!~O3_!ut5C!ut-!#3^'S3D!s='b!ut1E!ut'!t3-2S3F!ut$!s:1GO2S3HO2S3IO2S3J!u8&CQ3J!uL$DQ3I!s:&!s1%1Q3EQ3H!s:&!s1%1Q3FQ3G!s:&FQ3Gg01:R!ut>!$PD'hO3Q!~@+!s<,!~@9W!|{2WO2S3K!|~3Y!~@=W!~@&K!~@3Y!~@=X!tC2X!~@5Z!t@737Q!}bc!}W%!}h&hO2S3L!}bJh!}b9!}X%!}M%!s+$8!}G$Q3:!$<%/!zL/g!zL5M!zL-!s\+S3N!s='i!zL1O!zL'!xc-2S3P!zL$!s:1QO2S3RO2S3SO2S3T!}B&MQ3T!y|$NQ3S!y|&!s1%1Q3OQ3R!s:&!s1%1Q3PQ3Q!s:&PQ3Qg01;i!zL>!$W%,!zL-!s<,!zL9i!y/2iO2S3U!y23k!zL=!#vy%3U!zL3k!zL=j!tC2j!zL5l!zL~!zL+eO2S3V!zLJe!zL3S3W!zOEj!zO9j!zO5X!zO-!s\+S3Y!s='k!zO1Z!zO'!xf-2S3[!zO$!s:1\O2S3]O2S3^O2S3_!zO&XQ3_!z#$YQ3^!z#&!s1%1Q3ZQ3]!s:&!s1%1Q3[Q3\!s:&[Q3\g01=@!zO>!$]q'q!zO/!s<,!zO83;!y213;O2S3`!y523=!zO<3;!zO&`!zO23=!zO<3<!tC2<!zO43>!zO~!zO+qO2S3a!zOJq!#5uTl!zL9l!zL-S3b!zO&c!zO-!s_+S3d!s='r!zO1e!zO'!xf-2S3f!zO$!s:1gO2S3hO2S3iO2S3j!zO&cQ3j!z#$dQ3i!z#&!s1%1Q3eQ3h!s:&!s1%1Q3fQ3g!s:&fQ3gg01>V!zO>!$c5,!#@<1s!}E5k!ut-!$He'S3l!s='t!ut1m!ut'!sq/S3n!ut$!s:1oO2S3pO2S3!v'$r!u8&kQ3r!uL$lQ3q!s:&!s1%1Q3mQ3p!s:&!s1%1Q3nQ3o!s:&nQ3og01?l!ut>c!~r,!}E-!s<,!}E9^!|$2^O2S3s!|'3`!}E=^!}E&s!}E3`!}E9!zL1!sX'!zw,!tH+3bO2S3t!~+6`!u&2`!~+5b!~+8!#7v5i2=!#J#%!}4%=!|a3c!|a9c!yh5u!yh-!s\+S3v!s='f!yh1w!yh'!x#-2S3x!yh$!s:1yO2S3zO2S3{O2S3|!|^&uQ3|!y@$vQ3{!y@&!s1%1Q3wQ3z!s:&!s1%1Q3xQ3y!s:&!s1$!x~/g01AA!s5'!u^,!$NJ/?O1S3}O2S3~!uj$g01BKS40p+040!x]$S41g01BlS4!%&0'<!v=%43O1S44!s<%p+04!#ft'<!yG%4!#qq$O2!x1%!s5+O3!x,%S45g01CES4!sT-S47Q14!xf$!s4$8!w3'!xw&4!$$<$S49O2Q14Q49!zT0S4:g01ClS4;!sS/<!sz$!u/$2S4=!sz$!s7%!sz$3!sM&>!zC%4>!sO$!sz,?g01DSS4@!sS/AQ43!v1'!u7$!#Tw%1D!uW,Bg01E9S4C!sF,S4D!s_-!tM$5!s?$!s0$!sa,E!s|&!sC%S4F!sV,!#Uo$S4GQ10Q!ws%!#UD$S4HQ!wn,C!wn&IO1S4J!wn,8!wn'C!t1&!%/G$!wn+!s5'!tZ,KQ4!sO-S4L!wi'!s4$M!wi39!s?&N!wi&N!}r0S4OQ!wd%!sN'P!su$C!wd&Q!wd'C!su&:!sM&R!wd&R!wd2SQ!w_%!sN'TQ4I!w_0;!~3,!sZ'UQ!wZ%!sA%S4V!sZ-!tC$!#?G$!s0$!s\,W!sw&!sC%S4X!sV,!#@n$S4Y!s9$!s%0g01E_S4ZQ2Ag01F?S4[g01FkS4\!sD%GTS4]!s1%H=!s-&^!$Qo&4^g01I<S4_!s@%IeS4`Q!s%-g01JDS4aO1O1S4bO1S4cO1S4dO1S4eO2S4fO3S4gQ!t=$Q!sn$Q4cO2S4h!s:1bO2S4iQ!tZ$Q4^!s='`Q!t'$2S4jO3!s$%Q4[!sa1`Q4eO1S4kO2S4l!sB'!so+hO3S4m!s='iQ!sp'g01JcS4n!s@'j!sv'aO2S4o!sG$KOS4p!zN$2!#C?&O3!#CA+CQ10!s+'DQ10f4O2f2!#CY&O4f1!sD05O2f3!sD,O4!#C{+G!#C{8!s=8g01L;S4q!$V7[!yC$rg01L_S4s!s<'!{g$t!#D}%O6S4uQ!$WK'!s{@!$X<$I!yK+vQ4sg01MFS4w!yN%MiS4x!vz$r!sU'mO2S4yO3Q2UO3!tC'8!t@,!v/O!tnA4tQ2P!u['<O2S4z!$Z,&4{Q!$Y~^4t!$Yq1!$[f@Q2PQ!tJ+!ud^!xhW4zQ4sQ!xM0|!xMI!x=$Q!x8$Q!x3&z!x3':O2S4}O3S4~Q2R!x6O!vH@U!tz0!zDJR!uW18!s$%!#M,:!$\|$!$\t$i2>4__x!s4%>i2?4__x4!s4$?i2@4__x5!s4$@S5!#6^2Q4IQ1S!#7J%5!#@z%f3!#;+'!~R$!#:n,Q!#?;,f2O2Q14f2!#?+/Q43!sx-!#<?%f5!#@n'f6O2S53f3!s{-!sJ%4!#<b$54Q54!s?%!s+8!$^o'!s+$>!s+$?!s+$@S55f0f2f9p+04?f1f8f7f=f!#>7$O!#id$5i2A2r!vk%Ai2B2q!s2%Bi2C2H!$_6$Ci2D2H!#GA$Di2E2H!#P}$Ei2F2H!#Q7$Fi2G2H4!s2$Gi2H1r!s1$Hi2I1q!s1$Ii2J2H3!s2$Ji2K2H2!s2$Ki2L2H!x7%L!s+$<!s+$8!#<3/0!#AH+S56Q41Q45Q47Q4:Q4<Q4?Q4AQ4BQ4DQ4EQ!#@p$!#@c%HQ4KQ4LQ4OQ4PQ4SQ4TQ4UQ4VQ4WQ!#<f$!#<Y$50Q!vO=2`!vO'!vI%!vC%!v=%!v7%!v1%!v'%!u}%!ux%!us%!um%!ug%!ua656g01NLS57!ui$3!$^oQ!#}6-!s>/!%7w$58O1S59O1!s$IS5:O!$#o$V!s%$!$-;'D!wO$!{L$!wY%5:O2O2Q42!sH'5!u-1!t_5!s;/!s/-!tp%;!tjG<Q17Q2eO1O2S5=!t`315Q!sH%!tS3!%:h02S5>O2O2!s1%?!u]'!$%MK!$u+>S5@!td&S5A!tg'f0O!$-[&2Q13Q5@O1S5B!u54!%=`L!ve2!s%A!s_/@!u1=!s$KS5CO2S5D!#B%%!v\,5Q13!$#g+1S5E!uI:dO1S5F!sz1GO2S5H!x@7E!v7CIQ!ss1!s}/IO2S5J!tw23!#VU+1S5K!tC7K!tC$pO1S5LO2S5M!si5!#Ta'1S5N!sj32n!sW+!$,i,!sL+!sn+!$$D%!tQ4Y!t>2Z!sN:^!sN2_!sN:b!sN2g!sN:i!sN2j!sN:k!sN2l!sN:r!{`/s!sK:t!ya%!s$5S5OO!$4h%p+03l!yz$6Q5:!#D'$5Pg01NhS5QO2S5Rg01P1S5SQ5:O1O6!#4p73o!tG'3o!#4p35=!sH4!#3/'!ub,!~@$!sL1!%@W+2Q!~6$!sE1C!uF'!sk-H!sL4!zd2!zV$!sH1!zC2!z4$!sH0!z4<!sL%!z46!se0!z4>!sN1!z4=!sN1!z4=!sN1!z4=!sN1!z4=!sN1!z4:!sK1!z4<O2Q!#<x$5B!#;O;1!sp'41!y]9!sH1!#9f,T!y`2!sO1!y`$S5U!sH%f0!sG4CO2S5!%A=%!ye2!sO1!ye7!sH1!ye7!sH0!#4s<!{w0!#4s-!se/!#4s>!sN0!#4s=!sN0!#4s=!sN0!#4s=!sN0!#4s=!sN0!#4s:!sK0!ye:S5WO2!#4s&f0!#4p&@!#4p%XQ!#4k$YQ5SQ5@!#4f,!#@#'!#?-+!#3o1Yp!#6G%!#<z'5O!zz,E!zz<2!u,+2!zz:!sH0!#5Y:!sL1!th5!sE0!#5Y'S5Z!w8-5f0Q5G!#^^$!sV/!s?%IO!{M3K!t#4!{'8!sH/!{'=!xk1!{'-!tX0!{'>!sN0!{'>!sN0!{'>!sN0!{'>!sN0!{'>!sN0!{';!sK0!{'8S5[!s/%!{'2!$DL+!{1$\!{1&]Q5S!#D5,!{7,T!s+$U!y;01O2Q!#4}415Q5]!y/$S5^p!|x3!sC%IO2S5_!s^$!|q%!{_'K!{_<3!sl+3!{_:!sH0!{_<!sL0!{_5!sE0!{_-`!sn-^!sO4!uA$S5a!sK+!#8K$!sJ/!{|%L!vL3!{Z%!sO/2nO2S5bO!{]83O!{]:!t90!{]>!sN0!{]>!sN0!{]>!sN0!{]>!sN0!{]>!sN0!{];!sK0!{]6S5!$WE%!{]4!#zE+!{]$d!{]&eQ5S!#Jv,!{]%!#5C-!xb%!|}/!z}&!sH,e!sH315Q5e!xa$S5!%JB$!}B'!{T'N!{T<4!sn+4!{T:!sH0!{T<!sL0!{T5!sE0!#Fh6^!sL4!um8!sH0f!sH0!{p%!sG/!#7{<4O!{D:!se/!{D?!sN0!{D>!sN0!{D>!sN0!{D>!sN0!{D>!sN0!{D;!sK0!#Fg=!{A3!#}k+!{B$g!{B&h!{B$!#RO+!{C&`!s+$a!x83!#5,/!x81Q5h!sH'5bO2Q!|s,!{6&13p+047O!$]b+!xk%5!sz+5!#5]$!#v?$7!tw&i!uE/p!|I+i!u6&jQ5S!s~&!$^7'5j!vG45Q5j!t#&!$RR&!u4+!|m4!t`/!|m9!sH0!|m<!uP1Q5P!$_DS!%PsDS5kO2S5!%,c+!v=%XQ!s>%m!t|4!}~6!$^s$5\!sZ&n!#=5%o!u:7n!#=5%p!si45d!sf&q!s^7q!#5A%r!s^5g!s^&s!s^3!~i=5O!~i:!tE0!~i>!sN0!~i>!sN0!~i>!sN0!~i>!sN0!~i>!sN0!~i;!sK0!~i<!$2W$!{L56!sd+6!{L:!sH0!{L<!sL0!zF/!z;%!sE0!z;,40!#[2&Q!$2?&!s7$!$2=&5PO2Q1>!#[W+t!#qT-!#[o'!#q_-Q5t!t:$Q5t!#qa1;!sU,!$1O,!sU%2!sU$!$+\,Q4@!sU,!$0T&5P!$+J,Q4C!sH6tQ5:!sH+5P!s:&10!ua$@!ua3@!ua-X!ua&!#PH&u!ua2@!ua6u!ua&u!ua5@!ua6u!ua&u!ua5@!u?3X!ua3!sH4uQ5@!ua,X!s:&1!$30&H!uc1p+04IQ!$7_1I!ub&vO!$2r&!s8'w!ut0!s@,Q!$7O4J!sY&x!v'&x!v'3!sK,Q!$794K!sd&y!v:&y!v:3!sK,!$7-2L!sa&z!vI1!sA,!$6~2M!sW&{!s3$!#x`+6!sC/|!sV,N!s9&}!vt,N!vt5O!vt3O!s]&~!vt+!s8&60!vt4O!vt;P!sY&!#NX$Q61!vt7P!vt;Q!sd&!~f$2Q62!vt7Q!vt8R!sa&3!vt5R!vt8S!sW&4!s3$!vt2!sC%!sS,T!s6+40!#AE,3}O2S65!$:s+3}!#z+$66!$@c+!#As+!w6$3}!#B10!sj%7O2Q3~!$:s,68Q4!sM59!$:x%3}!#6$'1D!s_$Q14Q3~!s?$!$9q'6:Q4;!sj4;!sQ$!tw$!sj%!s4$!sj%2Q!$BH$!sj-<Q4@!sj4=Q6!$yu&67!$:X-6>Q4C!sU4?!sU,3~!#D`,!s\+@!sm$!sD%0p-!s%9!vl$!s%@4ZQ2AQ!$7V+!$8K'!s%%kO1S6AO1S6BO1S6CO2S6D!sR06BO2S6E!s:'f!$8x3!sx%dO2S6FO3Q!$;i&QCS6G!s1&lS6H!t^$!yu$I!$9T$6J!sq&!sM$Q6IQ4iO3S6KQ4oO3O3S6L!$:[+pO2!uA<6CO1S6MO2S6N!sy'!u:+!$:x'g!t<36FO3S6O!s='JQ4jO3S6PO3S6Q!tH8[!t+,6EO3!tY,!u8,oO3S6R!w3:!s%$6MO1S6SO1S6TO1S6UO1S6VO1S6WO2S6X!v~96VO2S6YO3S6Z!we1UO2S6[!s\:SO2S6\O3S6]!ty4lO3S6^Q6P!ub'!uf+!w25!vw/!w]%!wY8!sM0Q!sM=!wd'6E!st0!$>j'!t^-!$>t7!$>\,7O2S6_f3!s5&9O2S6`O4f2!sL'!$>v$f5!sG&;O2S6aO4!$?M-!sO04!sO&:O2S6bO4f;!t>08O2S6cf6!$?w-!$?yZQ!$<8h!%pF'JO1O2S6d!$=?&6eg01RUS6f!sk7f=O6!$<>^!$;PI!$:6%!$;P65!vk$gO3S6hQ6d!$@`d!vnn5!y?$i!$@3G6i!$@3k|!$=NO!vs%~Q6i!vZ~!vZ+!y]:>O6S6j!$FlF5!}T$k!vK4S6l!vN~!vN$O!tN$@O2S6m!$Bx<!xb$nO3S6oQ6k!zN~!zNU1nO2S6p!zN'!wR:?O6S6q!z?~!z?+!vo%:O2S6r!vo=JO2S6sO3S6tQ6p!voMg01S9S6u!tP9L!s=O!vH:@O6S6v!wFByQ2PQ6r!zi+!ss;AO6S6wO7Q!u$Q!st:BO6S6x!tiG!w;%6!$QC&5kO2S6yO3S6!|m,!z8Y!t#%nQ!st%{Q2TQ4y!#5cG!th%!t_&CO2!~F,7!$K\-G!xIP!tzE4}!tz&|!tzT!uc&|Q6g!z`+S6}O7S6~!u#C!zaR!#9<?r!$RvM!u&%2RQ2UO3S70Q2TQ6m!w2+S7!&/J^2nO2S7!&/H0S73!zn;CO6S74!xM0!sP:DO6!$Pq&!s$1!$Q#F!$Pw$!$Po$!$Pg$i2M4__x6!s4$Mi2N4__x7!s4$Ni2O4__x8!s4$Oi2P4__x9!s4$Pi2Q5__x10!s5$Qi2R!s5$!&0;$Ri2S4__p!s4%Si2T4__p!tX%Ti2U4__p!t`%Ui2V4__p!th%Vi2W4__p!$RS$Wi2X4__p!tj%Xi2Y4__p!tj%Yi2Z4__p!tj%Z!#OB]!$Rt,;O2f<!#Um'!$R`'3Q15Q53f<!#SN,75!s`0<O2Q14f<!#W=0!sh+!#l\$3f=!$T=2fAQ14f=!s]9!#_x-f<O2f>!$T|9>O2S76fD!sh6!#cE+f=O2f?!$Ti-!#eU%fFQ14f;!#eG%fGO!#d}%fH!s>%15f=Q5k!#dS%!tC&5f>!#6%$77!&nq$!sh$!#l7,!sM';!sM&8!vB-5Q78!v&$!#h:/5:f:!#V'$15f:f;O2S79Q5@!sv-2nf:O2fK!tw$M!u>%!s+b!$W:=!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0Q1S!uZ%p+04^p+04]O!&pG1!#i=&[O!#iv3[O!#i1&[!#iv'Q!#j^'!sD%f!#`K$!y3&FO2S7:Q14f8!s=$f8f?fFfMfGfN!$V<$[f!t<$]!t_$f=f>fDfEfKfLfRfSfTfVp+04QONpB!$Y{$[2r!$Xi$[i2\2q!s2%\i2]3H2!s3%]i2^3H2!$Y'$^i2_3H!#4<%_i2`3H!#4O%`i2a3H1!$WS$ai2b2r!sY%bi2c2q!s2%ci2d3H1!$Z}$di2e3H1!$Z~$ei2f3H1!$[#$fi2g3H1!$XA$gi2h3H1!$[%$hi2i2r!tM%ii2j2q!s2%ji2k3H1!u$%ki2l3H1!tA%li2m3H!$|8%mi2n3H!%GF%ni2o2H!u#%o!s+$!$YTqi2p1KpB012pf0O1!|+-op!#nx2!#uF1!#u;$!sH0!#u01!#t}$!sH/!#t}<6O!#t}9!se/!#t}>!sN0!#t}=!sN0!#t}=!sN0!#t}=!sN0!#t}=!sN0!#t}:!sK0!#t}=!wl17!s\+7!wl:!sH0!wl8!sH/!wl=7O!wl:!se/!wl?!sN0!wl>!sN0!wl>!sN0!wl>!sN0!wl>!sN0!wl;!sK0!wl:!%+^$!wl/8!s\+8!wl'40!$>e0!#us+!%\J-!#uy%\O2!%_M-!#eo$7;!#v#0!su2!#o?,7!#;}$Q7;!#><04;!s[3!#o6,!s[%2!s[$!#v31!s[2!#uo'\!#v91!sN:7!tE,!#vE+\!s@&1!#rO&C!v51p+04D!#rO2!%-B%7<O!#rO&!s8%!#rL3D!v35!sV%E!sh&=!v@&!#AV1!#rL$E!v<5!sd%F!sd&!%-U%7>!#rL6F!uu2!u1%G!sa&?!#rL4G!sW3!t:$!#yM$S7!sz$H!#rL1!sC'A!wN$w!vd,I!vd5J!vd3!#y>%7BO2Q5x!vZ4J!vZ5!#y'$4Q5y!vM7K!vM;!#y-%7!%9A%7C!vM7!#y825|!v@5M!sJ3}p+04N!v32!#y<%7DQ10Q60!s+$5Q68Q69Q6:Q6;Q6<Q6=Q6>Q6?Q!#qx0!}V1]O2!%1m,]!#ux$7E!#ux'!}i3]!$I|0]O2S7F!}z3!s<$G!}z;]!w$%1D!s1&!~&+G!zh&G!%h>%!~&7!sc']!#uy-1]!sc&2!sc$!~2<]O2Q7E!}b'F!~2<!sN1G!~257F!s@&1!#M9K!#M?%!#n>1!#ps&6Y!#pF9TO2S7HO3S7I!#oA2!sH&AO2S7JQ!#tR+!#s29!%0i5`Q6WO1S7KO1S7LO2S7MO3S7!#pJ'!sa'7H!sd-lO3S7O!t7'!u@+!#sq37LO1S7PO2S7Q!sn'N!tZ97KO2S7RO3S7S!sQ'!ue+]!#qb27!#wU4fO3S7T!s='K!#v?$7UO3S7V!#q{-O!#s_,!#rB,!#r:>!#q$,=O2S7Wf7!%2?,3Q6b!#rB,6`!#r='!}V$X!#r=56cf4Q6aO4f=!sQ&6O2!#qq^!%+}U39!%+}1!#eBIQ!s+$dO2S7Y!#eB239!#eB&?O2S7ZO3!#ro,mO1O2S7[!#i@e!#rLU6t!#nWh!#ozV!#hV&4yO3!#l9~!#l9,6e!#`nAd!#o_47\!v3~Q10Q!yG/6o!#vcQ!uD@i!{20S7]!suak!su2^!su`!#cC$4}!#dz'!#hE}4rO3Q2TQ7Y!#f8G7Y!ti$!sd'39!wX,7!uja[!va2_!umw!#gH%f!&og%!&pr&Q6q!w,~Q6{!#mh&GO2!w5%6g!w5H6g!#lQ,!sl+IO2!w=O!y5]y!#nT$7`!u%Z7`Q6s!tyN!#nN:!yO@0!|;2!{]H!%Ca%a!wV'!#m@'!#lu-v!#l]8!#lc^!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Ri2q5__x1!sq%qi2r!s5$!sz%r!s+$S!s+$T!#DvP7E!%>c'!#j<%!%S`']f=O2f9!#HL,!#kJ0!#i>$7O2S7a!#kT-Q!#kT1?O2Q14f?!#Lv0!sr+<!sr,;O2S7bf@O!%?x2!#Oh$S7cQ7cQ!#hH$9!#Ih+5f!%S<$!'W&,!s9$!&32%!sj&A!sj$!sZ&2ff;!#j|&!sk&Q15fA!#j=%d!}L$!u0-5Q7d!$sZ,!tF'?!sV&e!'WM$4f@!sQ$efAO!#\y+!sP$=f>!to+!s`%1aO2!#k=$fL!uc%!s+t!#jlfq!s+$r!s+$!#jx%!#jT&p+04_Q2gO2f2fMf?fFf1!#LQ'fN!#i>%fG!#]Q/_p+04`f7fE!#iH%^f_p+030p+031p+033p+03?fTfXp+047OM!|R$!#gq$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!'#U$g!s+$!&}k$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$!#h+w!#h#7qp!#^K2!#bo7!sH/!#bo<8O!#bo9!se/!#bo>!sN0!#bo=!sN0!#bo=!sN0!#bo=!sN0!#bo=!sN0!#bo:!sK0!#bo;!wH19!sZ+9!wH:!sH/!wH=9O!wH:!se/!wH?!sN0!wH>!sN0!wH>!sN0!wH>!sN0!wH>!sN0!wH;!sK0!wH8!#g7/!wH$:!sZ+:!wH'40!$v?0!#g7+!s=,!#g7'dO2!%y]0<O2S7f!#\;0!su2!#g7-f!tN$Q7f!#`N2!s[3!#g7-!s[$2!s[$!#\'1!s[2!#_}'d!#\'1!sN:7f!$xn+!#<}'d!s@'!#cQ&E!v51p!#e1$!#cQ0!#eB$O2Q7>!#cN3F!u~5!#bu$!#ea&g!v3&g!v33!sK,!v/1!'l,$Q7@!#cN6H!v'3v!#cN4I!sJ3xp+04J!#?S+B!s<$y!u{,K!u{5L!y--zO2Q7C!uq4L!uq55{!ud%5{!ud7M!ud55}!ud%5}!ud7N!u@3~!ud5O!sJ26!|M$P!#f41!$^Y%10Q6!s+%!#f1N!yw,CO2Q!%pb&!|P4C!%$=0CO2S7hO2Q3b!|P;!su$MQ11Q3tQ14Q!%{51!|H1!sS$!%p4,3b!vY%!&+6$!|H:!s[$!%oI&7h!|H<!sN03b!|H57h!s@'!#GRK!#d3:6[O3S7i!#b:26EQ4g!#cb;!#e|'!s_+!#c,'!t#,EO3S7j!s=37J!$\@&Q4lQ!#bt2!$WS:\!s/'!#dg&!t#,lQ!$\D2!#cWN7Xf<!#cM,4Q!$Vi/6cf6Q!$VZ?5!#c~$3Q6_!#cA^!%myI!%hR5rQ7ZO3Q!#b0~!#b0?h!#b0~!#b0@~!#a}P!#`h~!wd46t!#`hP!#`;D!#_fD!#\Mx6z!$HM/S7k!u|B!$HP-z!#Z}&L!#Z}O!$Ht\!#YLEv!u@+l!#YOGvQ3a!#YG=j!#YA~!#YA6!#Y8$!#Y%%!#8LI!%qH6<O2f8!#Xl;7af!$,S,S7m!$EX4!sF0n!#?a%76Q14f>!#BN%o!#X~47!t+$b!$D'-S7p!sC&>!#Xw%qQ!s%%!#@Z$77!#sL$r!$C8+7!%CR,!#@~$5f<!#Wt%s!+38$4f=!sQ$sf>O2O2S7tO!#LQ&79!sw%u!s`+1qO2f!$EI%!tc%!s+b!#WblSf0Q1S!#WI+!#W@&_fG!#>X'p+04ap+04b!#W@,`fap+01UfTfZp+03iO!#U,$!#W1~!#W1~!#W1Rsp!#NE1!#RE<:O!#RE9!se/!#RE>!sN0!#RE=!sN0!#RE=!sN0!#RE=!sN0!#RE=!sN0!#RE:!sK0!#RE9!v|1;!sX+;!v|>;O!v|:!se/!v|?!sN0!v|>!sN0!v|>!sN0!v|>!sN0!v|>!sN0!v|;!sK0!v|6!#VA/!v|$<!sX+<!v|'!%&x/!#P6/!%&b31<Q5gO2!&D_1<O2S7v!#Lr1!sx2!#VE-v!tR$Q7v!#PR2!s\4!#S=-!s\$2!s\$!#L|2!s\2!#P\'g!#L}2!sO:7v!%&:4!sd$!sA%!#SL&G!#SL4H!v7,7AO2Q7@!#SL3H!#SL5w!ux%5w!#SL6I!#SL5x!us%5x!#SL6J!uE2!#Rp$!%6$%7w!#SY4!%5v27!%5[$!uq,z!v]${!uq,M!uq5N!uq-DO2Q5}!uq4N!uq56!%sp$Q60!uq7O!uq5!%5$$2Q61!uq7P!uq8!%4X%!un4!%4p3>p!%4U'!s0$!sV+63Q10Q64Q!#VIN!$_~P1!#SG=NO3S7x!#QN&J!#QN+4m!#SG<!#R/&!s_+!sv,D!#S#'7!%-I&!%-i+F!s/'JQ7UO!$78B!#R]>!%%S'6a!$6w0!%%?/!$6r45Q7XO4f3!s8'b!$7n-!$6}~!$6}5!#J{$3}O2S7y!$70W!#SX47yQ6iO3Q7Y!#SX~!#SX@p!#SX~!#SX?!#VFO!$}{~!#SX7k!$5Bkp!yD0!#S`e!#Q/?Y!t<P!#TT97k!$1I^6vQ6}!u`F!xA,6w!#R8~!#R8CB012T!s+$U!s+$V!#7XS66!$+J2!#R\&3}!#R\37mQ!#Qz&f@Q!#Qo,7pQ!#QE-7rfEO2Q11fGQ7tO2Q7ufJ!sQ%!s+b!#P@m!s+$!$lp/!$lX,f@!#S-%zp+04Z!#E:'ZQ2nO2Q7:f2fFf8f?f1fG!$kZ$Zf@!#IH0\p+04]f7f>!$kb%[f\f]fMfU!#@'$!#Na$!#Pw$!#PM~!#PMx!#L,1<O!#L,9<!#Hn,!#L,>!sN0!#L,=!sN0!#L,=!sN0!#L,=!sN0!#L,=!sN0!#L,:!sK0!#L,6!#ES$@!#ES4A!#wi2A!#D}%!#CZ%!s5'!#Eg1A!#Eg4!sV%B!#GS%!#u5%7!#u57B!#Et4!sd%!$ak$S7|O!#Ki$|!#F%6C!#ES17<!#Ew4D!sJ3=p+04E!sL+!ub%!#zq%10Q7>Q!#Hq'F!vD5G!#Hq,?O2Q7g!v04G!v05!#z?$4Q7@!u{7H!u{5!#L=$2Q5w!un7!#zL27B!un5!#L025yp+04K!#6H+!$@u$C!#H3-Q1!s%O!%O=2!#sB'QO3S7}!#GD&!#rj'S!#Gj3XO3S7~!#GR&!%OF'Y!#H%+!$X3'J!%Na$80!#Gp3S81!tY3!tB5!t4,Z!t=1HQ10!'pm$6[!tE+6OQ7UO3S82!t:43!um<!$[P+PO1O2O3S84!tL'!v'=!ul,DO3S85!s='^Q80O3S86!tP47!ud4}!umF[!t>4EO3S88!#x&1!t2&9!t23!uAQNO3S8:Q!u36;!u3`85!t}9<!t}`7HO3S8=!t}7>!w2j\O3S8?!u39@!t24M!sf'!$d]&8=!s8'O!y,&A!si0B!si4!$ba'R!tZ4[O3S8C!sF'!|o+O!&m@%S8D!t&0E!wxa:!uk9F!wxX!$$^&8?!s8'^!s/'J!%\s$8GO3S8H!t@6I!#3'V7H!s/'TQ!~k/!s|+J!y7a^!t,-G!t,/!t/+K!z@i7JO3S8L!wS9M!wSW88!|?7N!zHE88Q!yy2O!{hFLQ!{Z2P!s[&!v@+!wR+!xY+!y|+!{'+!|8+!}++!~A+!#3K'!#4R'!#5\'!#6q'!#8L'!#9i'!s/,!#8g3!up65!up3Q!s[4!up58!up3R!tw4<!uC4!uU+!ug+!uy+!v3+!vE+!vW+!vi+!v{+!wa'!xG+!yC+!w>~!uW+!v='!w>G!sS,!se'!wP?:!wP3S!s[4!wP55!wP3T!uC4!w>b!v{+!w5+!wG+!{Vt!u3+!uq'!w>Z!|'+9!sw4!v>t!zV~!zV4!v>5!~nX!v>k!zW?:!zW3U!s[4!{i5?!{i3V!tA'!zVk!sw+U!uC3!w>~!w>+!~n4!zVZ!u3+!v>>!zVY!v>k!#6-i!#9FY!v>G!yV~!yV4!#9Fj!}n5!v>}!yV~!yV4!#@vi!v>G!#4,>=!#4,2W!s[4!#5?4?!#5?2X!tA'!zV~!zVX!tg+!uM'!w>l!}nGW!tU4!zV~!zVX!v>G!#5-j!#8F4!v>k!yV~!yV4!#C6~!#C62!yV~!yV|!#C6~!#C62!v>G!#If~!#IfD!v>}!|nk!#If~!#IfD!|n}!#7Fj!yV~!yVX!#B6~!#B62!yV~!yV|!#B6~!#B61!v>5!#etY=!#aG8Y!s|3!#etPCQ!#eX7Z!u''!{@~!{@4!tC+!uJ'!#Bx~!#BxW!tg+!v>P!{@k!v>Y!#Bx~!#Bx2!v>Y!yV~!yV4!#Bx~!#BxD!yV~!yVj!#Bx~!#BxD!v>5!#IP~!#IP2!v>~!v>4!|nk!#IP~!#IP2!|n~!|n4!#7Fj!yV~!yVX!#Bx~!#BxD!yV~!yVj!#Bx~!#Bx2!#aH4!yV~!yVX!#aH|!|nG!v>k!yV}!#z@~!#z@1!#7F5!yV~!yV|!#A6~!#A62!yV~!yV|!#A6~!#A62!v>G!#Gf~!#GfD!#x@~!#x@V!v>Y!#Gf|!#x@~!#x@V!yV~!yVj!#A6~!#A62!yV~!yV|!#=vQ!&qD5!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$E!&=<I?O2f8!%Xj/7X!%,@-b!%,@@`f5Q7W!%,@-af7!t%&>!&=?$!%,B\!%&vX7Z!%&v~!%&v?!&=X%KO2S8[!%%<j7Z!%#~P!sr?8[!%$rf!%1dE27!&3o$!%T6'!%+qC!+kp'29!&ys,!%-[C!%UxU!y@&iQ4rO3S8\!&w&/!wRB!uK$!'2}'!tn~Q6kQ3aO3S8]!tnUk!tn~!tn+pQ3VO3S8^!tnUp!tn~!tn'7[Q3LO3S8_!tnT7[!v^~!v^+nQ39O3S8`!v^Un!tn~!tn+s!|-&a!tnUs!tnL!wTGY!#4\I!ubXvQ!',M/!'+FnsQ!'-PR8a!vW,!tXon!tXU`!tXx!&Gk%!w5,w!t-r[!u`U_!w:yp!tXU^!tXyk!tXU]!}w-!tAWi!tAU\!tA+!s$1!~TD!%m\C7l!#3@Y!'6K<73Q6x!tl074!%A~8!%B0~!%B05ri2s5__x1!sq%si2t!s5$!'4L$t!s+$!%BT0!%1sX!%lW'!'t&$3!'1\/!sC1!&Ft$5!'2$2!sG$@!%lx$8bQ8b!%5E%27f6O2Q12f6!#D9$!%bK'5fA!&%l$5!&0~%2nfAO2S8c!sJ2q!sJ'!s@4e!s@<h!s@9@!&iU$!t@-@O2S8d!sJ2!td+!s@%!sO$C!sJ'f>!&G_$!%='%fB!&Gn-fB!&,V%!sH/C!sH0C!&I[,!sH'Df@!'3[$!s9,E!s[0E!uI$!s[1F!sH0F!v,$!sH1G!sH0G!vi$O!%>h'fH!sE0H!u0+!s$1!x7&7zfA!sT%AQ15Q7zfB!sF'!vU$>f?O2!v80Q5:!&J[-!sB$!'6J2?O2fOO2O2fQ!%H4=!s+k!&Jzrs!s+$t!s+$!%I6/!'6b1Op+0!+}'$!%d3'!%Bv&LQ1bO2f1f8!,4k,!&2s'!,?D'!,Fv'!,NM'!,QL'!%FZ%f2!su$f9!%G-0N!tN$f7f>fMfNfPfdfup+0!,d1$Zp+02=p+02Op+02_f?fGp+04!%C8$ORpB!+fAzpB!%I3&n21110!s#$2!s/$!s'$!sF$8!sF}i2u2H!%v$$u!s+$p!s+;Q1Sei2v3MS!'8N$vi2w3MB!s3%w!sD%x3AT!v?%xi2y3AT!vX%yi2z3_H!t[%zi2{3OPs!s3${f1f0O2n200!tj&12!s/&!u0%i2|3OP!#9C$|!sS+1!sS;}3OP!'Fh$}!sSE~2_H!s2$~!sR=i303OP!x3$3!#:}$Ji313ODipB0131i323OD!uC$32!uCD333OD!uC$33!tnD343OD!uC$34!sSC!u=C!z'-~i353OF!u%%5!u%E63OF!u%%6!u%E73OF!u%%7!sSE83OF!s3$38!wG?93OF!wG%!'>'$!'=&$zi3:3OS!u=%:!u=E;3OS!u=%;!thE<3OS!u=%<!w@ci3=3OS!u6%!,=`$L!u6'>3ON!u6%>!u6E?3ON!u6%?!u6E@3ON!u6%@!u6eA3ON!u6%!~9%<i3B3_H!t-%B!uC%!sf'1!ta<C3OR!u6%C!sSED3OR!t-%D!{`nzi3E3OC!w9%E!w9EF3OC!u%%F!w9EG3OC!u%%G!w9eH3OC!w9%!-\>%i3I3OT!#3z$Ii3J3OT!u=%J!u=EK3OT!u=%K!u=EL3OT!u=%L!w@ii3M3OR!u=$3Mi3N3RSP!s3$!#Im$~i3O3SP3!tA$O!uCEP3S!#8\$3P!sSEQ3S!#8\$3Q!z2+0!tu;R3MSB!th$Ri3S3MSM!s3$S!sf$R!s+$S!v^ET3_H6!sS$T!{MEU3_H5!sS$U!sSEV3_H4!sS$V!tUEW3_H!vr%W!sSEX3_H!vr%X!xbG3B!y0Hz!yVkY2Qd!tF$Yi3Z2Qf!s2$Z!x??!uM%[2Q!|2%[!v{E\2Qn!sR$\!vME]2Qp!sR$]!s~E^2Qr!sR$^!sRE_2Qc!sR$_!tRE`2Qt!sR$`!sREa2G!zP%a!sR+!vR<b2G!zO%b!sREc2G!zN%c!sREd2G!zM%d!t~Ee2G!zL%e!sREf2G!~?%f!sRB!wx$2ui3g3W!#@0%gi3h1a!s1$hi3i1!xo%ii3j2m!yO%ji3k2mb!s2$ko").
Qed.

(* [comment removed for export] *)
Lemma clear_prim0 : forall a, shad (al_space_beg L) <= a < shad (al_space_beg L) + shlen K_REGION -> aknown L a -> False.
Proof.
  intros a Ha K. layout. pose proof (ad_fake_res L ALO) as DFR.
  unfold adisj, aknown, KLS, AIMG_HI, AIMG_LO, AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, K_REGION in *. change (2^32) with 4294967296 in Ha.
  rewrite !shad_div, shlen_div in Ha. rewrite !shad_div in K. unfold ASHOFF in K, Ha.
  destruct K as [K|[K|[K|[K|K]]]].
  - clear -K Ha SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha DFR RSP OF0 SP3 OR1 ORH SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha SP2 SP1 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha SP1 SP2 OTs OT2 OCs OC2 OR1 ORH ONs ON2 OSs OS2 OFs OF2 ODs OD2 ATR ATA. Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
Lemma clear_free_shadow : forall x,
  (AIMG_HI <= x < KLS \/ K_HIGH_MEM <= x < ATOP) ->
  Forall (fun iv => ~ (fst iv <= x < snd iv)) (astartup_hulls L) ->
  aknown L (shad x) -> False.
Proof.
  intros x Hx HF K. unfold astartup_hulls in HF.
  repeat (apply Forall_cons_iff in HF; destruct HF as [?H HF]). cbn [fst snd] in *.
  layout. unfold K_HIGH_MEM in Hx.
  unfold aknown, KLS, AIMG_HI, AIMG_LO, AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *. rewrite !shad_div in K. unfold ASHOFF in K.
  destruct K as [K|[K|[K|[K|K]]]].
  - clear -K Hx ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Hx H8 RSP SP3 OR1 ORH ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Hx H3 OF0 SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Hx ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Hx OTs OT2 OCs OC2 OR1 ORH ONs ON2 OSs OS2 OFs OF2 ODs OD2 ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
Qed.
End Geo.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Frame.
Variables (L : alayout) (W0 : list (Z * Z)) (m m' : amem).
Hypothesis MU0 : munch W0 m m'.
Hypothesis WM : wmono asegs m m'.
Hypothesis SU0 : sec_untouched L W0.
Let W := List.filter nonempty W0.
Let MU : munch W m m' := munch_filter_nonempty W0 m m' MU0.
Let SU : sec_untouched L W := sec_untouched_filter L W0 SU0.
Let NE : Forall (fun iv => fst iv < snd iv) W := nonempty_filter W0.

Section WithLayout.
Hypothesis ALO : alayout_ok L.
Lemma D_inst : forall A k, AINSTANCE + 72 <= A -> A + k <= AINSTANCE + 728 -> 0 < k -> disjoint_from W A k.
Proof. intros A k H1 H2 H3. apply (su_disjoint L); [exact SU| exact NE| exact H3|]. intros a Ha. apply (clear_inst L ALO). lia. Qed.
Lemma D_ptr : forall A k, al_ptr_array L <= A -> A + k <= al_ptr_array L + 8388608 -> 0 < k -> disjoint_from W A k.
Proof. intros A k H1 H2 H3. apply (su_disjoint L); [exact SU| exact NE| exact H3|]. intros a Ha. apply (clear_ptr L ALO). lia. Qed.
Lemma D_chunk : forall mb ms n A k, sec_wf1 L (CSec mb ms n) -> mb <= A -> A + k <= mb + ms -> 0 < k -> disjoint_from W A k.
Proof. intros mb ms n A k WF1 H1 H2 H3. apply (su_disjoint L); [exact SU| exact NE| exact H3|]. intros a Ha. apply (clear_chunk L ALO mb ms n); [exact WF1| lia]. Qed.
Lemma D_shadow : forall mb ms n A k, sec_wf1 L (CSec mb ms n) -> shad mb <= A -> A + k <= shad mb + ms / 8 -> 0 < k -> disjoint_from W A k.
Proof. intros mb ms n A k WF1 H1 H2 H3. apply (su_disjoint L); [exact SU| exact NE| exact H3|]. intros a Ha. apply (clear_chunk_shadow L ALO mb ms n); [exact WF1| lia]. Qed.

(* [comment removed for export] *)
Lemma asec_chunk_frame : forall mb ms n idx lv,
  sec_wf1 L (CSec mb ms n) -> asec_chunk m (CSec mb ms n) idx lv -> asec_chunk m' (CSec mb ms n) idx lv.
Proof.
  intros mb ms n idx lv WF1 CH. pose proof WF1 as WF0. cbn [sec_wf1] in WF0. destruct WF0 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & _). rewrite <- G4 in MSR, MSM.
  assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8).
  { unfold granules, SEC_UOFF. rewrite !shad_div, shlen_div. clear -G1 G5 RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }
  destruct GR as (GR1 & GR2 & GR3).
  cbn [asec_chunk] in CH |- *. destruct CH as (H1 & H2 & H3 & H4 & (b1 & ctx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
  unfold SEC_UOFF in *.
  split; [eapply cells_frame; [exact H1| exact MU| exact WM| cbn; eapply D_chunk; [exact WF1| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply junk_frame; [exact H2| exact MU| exact WM| intros _; eapply D_chunk; [exact WF1| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply cells_frame; [exact H3| exact MU| exact WM| cbn; eapply D_chunk; [exact WF1| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply junk_frame; [exact H4| exact MU| exact WM| intros _; eapply D_chunk; [exact WF1| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split. { exists b1, ctx. split; [| split; [exact B1| split; [exact B3| exact CX]]].
           eapply cells_frame; [exact H5| exact MU| exact WM| cbn; eapply D_chunk; [exact WF1| | |]; clear -RSR NSE MSR G4 G5; lia]. }
  split; [eapply junk_frame; [exact H6| exact MU| exact WM| intros _; eapply D_chunk; [exact WF1| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply fill_frame; [exact S1| exact MU| exact WM| intros _; eapply D_shadow; [exact WF1| | |]; clear -GR3 GR1; lia]|].
  assert (GRP : 0 < granules n) by (unfold granules; rewrite shlen_div; clear -G5; Z.div_mod_to_equations; lia).
  split; [eapply cells_frame; [exact S2| exact MU| exact WM| cbn; rewrite Nat.add_0_r, Z2Nat.id by exact GR1; rewrite GR2; eapply D_shadow; [exact WF1| | |]; clear -GR3 GR1 GRP; lia]|].
  eapply fill_frame; [exact S3| exact MU| exact WM| intros POS; rewrite GR2; eapply D_shadow; [exact WF1| | |]; clear -GR3 GR1 POS; lia].
Qed.
End WithLayout.

Theorem asec_frame : forall st st' X X',
  ASEC_of L st X m -> sec_same st st' -> ASEC_of L st' X' m'.
Proof.
  intros st st' X X' (WFS & ARR & INST & PZ & SHZ) (EN & ER & EP & EL & PERM).
  unfold ASEC_of, ASECc.
  pose proof WFS as (ALO & WP & WR & WL & WB & WF1 & WD).
  assert (ALLSEC : forall ch, In ch (sec_chunks_of st) -> exists mb ms n, ch = CSec mb ms n /\ sec_wf1 L (CSec mb ms n)).
  { intros ch Hin. pose proof (proj1 (Forall_forall _ _) WF1 ch Hin) as W1. destruct ch as [c n|mb ms n]; [destruct W1|].
    exists mb, ms, n. split; [reflexivity| exact W1]. }
  split; [| split; [| split; [| split]]].
  - (* [comment removed for export] *)
    unfold asec_wf. rewrite EP, ER, EN. split; [exact ALO|]. split; [exact WP|]. split; [exact WR|]. split; [| split; [exact WB| split]].
    + rewrite (Permutation_length PERM). exact WL.
    + rewrite Forall_forall in WF1 |- *. intros ch Hin. apply WF1. eapply Permutation_in; [exact PERM| exact Hin].
    + eapply sec_disjoint_perm; [apply Permutation_sym; exact PERM| exact WD].
  - (* [comment removed for export] *)
    destruct ARR as (order & PO & U64 & JK & PER). exists order.
    assert (LEN : Z.of_nat (length order) = a_nsec st) by (rewrite (Permutation_length PO); exact WL).
    split; [eapply Permutation_trans; [exact PO| apply Permutation_sym; exact PERM]|].
    split; [| split].
    + destruct order as [|o0 order'].
      * destruct U64 as [[B0 [B1 _]] [V0 [V1 _]]]. split; [split; [exact B0| split; [exact B1| cbn; intros; lia]] | split; [exact V0| split; [exact V1| cbn; intros; lia]]].
      * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ARepFrame.u64arr_frame; [exact U64| exact MU| exact WM|]. rewrite length_map. apply (D_ptr ALO); cbn [length] in LEN |- *; clear -LEN WB WR; lia.
    + rewrite EN, ER. eapply junk_frame; [exact JK| exact MU| exact WM|]. intros POS. apply (D_ptr ALO); clear -POS WB WR; lia.
    + intros i ch Hi. destruct (PER i ch Hi) as (lv & LV & CH).
      assert (Hin : In ch (sec_chunks_of st)) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact Hi]).
      destruct (ALLSEC ch Hin) as (mb & ms & n & -> & W1).
      exists lv. split; [| eapply asec_chunk_frame; [exact ALO| exact W1| exact CH]].
      rewrite LV. unfold sec_live. split; intros [p Hp]; exists p; [apply (proj2 (EL p mb ms n)); exact Hp| apply (proj1 (EL p mb ms n)); exact Hp].
  - (* [comment removed for export] *)
    destruct INST as (I1 & [srt I2] & I3 & I4 & I5 & I6). unfold asec_inst. unfold AINSTANCE in *.
    split; [eapply cells_frame; [exact I1| exact MU| exact WM| cbn; apply (D_inst ALO); unfold AINSTANCE; lia]|].
    split; [exists srt; eapply cells_frame; [exact I2| exact MU| exact WM| cbn; apply (D_inst ALO); unfold AINSTANCE; lia]|].
    split; [eapply junk_frame; [exact I3| exact MU| exact WM| intros _; apply (D_inst ALO); unfold AINSTANCE; lia]|].
    split; [eapply junk_frame; [exact I4| exact MU| exact WM| intros _; apply (D_inst ALO); unfold AINSTANCE; lia]|].
    split; [eapply cells_frame; [exact I5| exact MU| exact WM| cbn; apply (D_inst ALO); unfold AINSTANCE; lia]|].
    eapply junk_frame; [exact I6| exact MU| exact WM| intros _; apply (D_inst ALO); unfold AINSTANCE; lia].
  - (* [comment removed for export] *)
    unfold aprim0 in *. eapply azero_frame; [exact PZ| exact MU| exact WM|]. intros POS.
    apply (su_disjoint L); [exact SU| exact NE| exact POS|]. intros a Ha. apply (clear_prim0 L ALO). exact Ha.
  - (* [comment removed for export] *)
    intros x Hx HF HC.
    assert (SX : 0 <= shad x < 2^64) by (rewrite shad_div; unfold ASHOFF, K_HIGH_MEM, AIMG_HI, KLS in *; pose proof atop_range as ATR; clear -Hx ATR; Z.div_mod_to_equations; lia).
    assert (HC0 : Forall (fun ch => ~ (sec_mb ch <= x < sec_mb ch + sec_ms ch)) (sec_chunks_of st)).
    { rewrite Forall_forall in HC |- *. intros ch Hin. apply HC. eapply Permutation_in; [apply Permutation_sym; exact PERM| exact Hin]. }
    rewrite <- (SHZ x Hx HF HC0). apply MU. rewrite wa_unsigned by exact SX.
    eapply (disjoint_outside W (shad x) 1); [| clear; lia].
    apply (su_disjoint L); [exact SU| exact NE| clear; lia|]. intros a Ha K. apply (clear_free_shadow L ALO x Hx HF). replace (shad x) with a by (clear -Ha; lia). exact K.
Qed.
End Frame.

(* [comment removed for export] *)
Theorem asec_hs_frame : forall L st st' X X' m m' W,
  ASEC_of L st X m -> munch W m m' -> wmono asegs m m' -> sec_untouched L W -> sec_same st st' -> ASEC_of L st' X' m'.
Proof. intros L st st' X X' m m' W HS MU WM SU SS. eapply (asec_frame L W m m' MU WM SU); [exact HS| exact SS]. Qed.
End CANSEC1.
