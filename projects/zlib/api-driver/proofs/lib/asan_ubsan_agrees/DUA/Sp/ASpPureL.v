(*            ((e) the ASan spine, glue layer, r0 DRAFT,           ): the laws of ASpPure's functions and the glue's
   pure layer over the ASan D-state (pointer type AsanCtrl.aptr, ArmSpecA's dinv): the twin of                  's
   parts the glue uses, without the library invariant (the glue's is the trivial one, as SpineGlueU's LIT), of
   DslPrimDFacts' vnote_upd / zalloc_push / zalloc_ok, and of SpineGlueU's pure lemmas (l0_facts, vop_facts, fl_pre,
   fl_facts, pkeep). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslPrimDFacts DslRunDFacts VmRepA ArmSpecA DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ASpPureL () := KReplay.lz_vm "##fzI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec6DState6dstate00C!sw[4Spec8AsanCtrl4aptrI8!tk^Zlib2zt00!sld4zobj00I:!snZ3DUA2Sp8ASpPureL3vfA00C56Stdlib6ZArith6BinInt1Z2leK!wz?1!s`<3add!x],4Init5Logic2eq00!s@29Datatypes4list!x$^!xy4_prog!suk5d_cf!stl8d_op_off!swk4d_fe!ssk9d_repeats!ws=bool!wsm7d_ters!u8l:d_step_max!wynbudget!ujnsteps!{Wnn_ok!vann_liberr!vann_skip!swk<d_saw!ttr9d_last_rc!tunalloc_ba!{Im8d_digest!#58mrng!~P=prod!~Pparena!{dnlive!#?M=N!u3m=!u3&_calls!#=$[6Common3Dsl8Dsl!u>%handle!tzm3d_h!#5Znlock!#4bnbits!yknn!svo9d_sched32!sxn!~i%n!xNnt!#BL73an!}fn4d_pc!#Cy<!#<Wm7d_n_chk!zsnn_fail!swk;d_out_bytes!v0>ul!#Gf?2!sD=8positive01!sKG!spH3!#5Rmout_written!#I^9x!z7m5!t>$C!#:5:3appK!#M%o1C!uJ78eq_transC4!x`&9micromega;ZifyClasses7rew_iff!y/<4of_N!skB5mkrel!tV87iff_sym!t-34Znat3N2Z7inj_iffK!#N@:1!sa<9is_nonneg!u4<8max_spec!xg9or!#P`?tK!#Oc@2I!v65:ZM!vA,!sw$!xP$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol!#3S>1Z03!wbB!tV76VarMap1t03!sD@!sbA!xd7!sD,!xV75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!#F~<uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!y2>5PExpr!|2F3Op205K!v?A1!smI!sMJ!zS=6option!u,8!vG33!xb<8B!sJ&!sH6!}G-CZ!sT$Checker_sound!u~=bool01!sxA=!sx0!sR6!{g&4find!x'E3!sIE5!sIE1!#9&9x!#;Z=ind_!u6,5Lists4List9app_assoc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** DslPrimDFacts' D-state functions over the ASan pointer type *)
(* ===================================================================== *)
(** the D-state after [dsl_vnote_v L fold line] *)
Definition vnote_updA (L : dsl_limits) (fold : bool) (line : list Z) (d : DS) : DS :=
  let l := note_clip L line in
  let n := zlength l in
  let d1 := sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d) in
  if d_terse d then d1
  else if Z.of_N (DSL_OUT_MAX L) <? d_out_written d + n then d1
  else sd_out (sd_out_written d1 (d_out_written d + n)) (l :: d_out d).
(** the D-state after a GRANTED [dsl_zalloc L n] that returned block [p] *)
Definition zalloc_pushA (L : dsl_limits) (n : N) (p : aptrA) (d : DS) : DS :=
  let total := Z.of_N (DSL_ARENA_HDR L + n)%N in
  sd_arena_calls (sd_live (sd_arena d ((p, total) :: d_arena d)) (d_live d + total)) (N.succ (d_arena_calls d)).
(** whether the caps grant the request *)
Definition zalloc_okA (L : dsl_limits) (n : N) (d : DS) : bool :=
  negb (DSL_BUF_MAX L <? n)%N && negb (DSL_LIVE_MAX L <? Z.to_N (d_live d) + (DSL_ARENA_HDR L + n))%N.

(* ===================================================================== *)
(** ** Slots *)
(* ===================================================================== *)
Lemma hclear_relA_slots : forall slot (d0 d' : DS), hclear_relA slot d0 d' ->
  nthN slot (d_h d') h_empty = h_empty /\ (forall j, j <> slot -> nthN j (d_h d') h_empty = nthN j (d_h d0) h_empty)
  /\ length (d_h d') = length (d_h d0).
Proof.
  intros slot d0 d' [[E ->]|[_ [E _]]]; [auto|]. rewrite E. destruct d0; cbn. rewrite !nthN_nth, set_nthN_set_nth.
  split; [| split; [intros j Hj; rewrite !nthN_nth| apply length_set_nth]].
  - destruct (Nat.ltb_spec (N.to_nat slot) (length d_h)) as [Hlt|Hge]; [apply nth_set_nth_same; exact Hlt| apply nth_overflow; rewrite length_set_nth; lia].
  - apply nth_set_nth_other. lia.
Qed.

(** after teardown every slot is the empty entry *)
Definition slots_emptyA (d : DS) : Prop := d_h d = repeatN (DSL_HANDLES Lz) h_empty.

Lemma slots_emptyA_of : forall d : DS, length (d_h d) = 16%nat -> (forall j, (j < 16)%N -> nthN j (d_h d) h_empty = h_empty) ->
  slots_emptyA d.
Proof.
  intros d Hlen Hall. unfold slots_emptyA. rewrite repeatN_repeat. cbn [DSL_HANDLES Lz N.to_nat Pos.to_nat Pos.iter_op Nat.add].
  apply (nth_ext _ _ h_empty h_empty); [rewrite repeat_length; exact Hlen|]. intros n Hn.
  rewrite nth_repeat. specialize (Hall (N.of_nat n) ltac:(lia)). rewrite nthN_nth, Nat2N.id in Hall. exact Hall.
Qed.

Lemma slots_emptyA_kinds : forall d : DS, slots_emptyA d -> Forall (fun e => h_kind e = 0) (d_h d).
Proof.
  intros d E. unfold slots_emptyA in E. rewrite E, repeatN_repeat. apply Forall_forall. intros e He.
  apply repeat_spec in He. subst e. reflexivity.
Qed.

(* ===================================================================== *)
(** ** The VM-frame relation *)
(* ===================================================================== *)
(** [vfA k c f d d']: from [d] to [d'] by cursor reads, at most [k] note lines, [c] n_chk bumps, [f] n_fail bumps *)
Record vfA (k c f : Z) (d d' : DS) : Prop := mkVfA {
  vf_prog : d_prog d' = d_prog d;  vf_cfg : d_cfg d' = d_cfg d;  vf_op_off : d_op_off d' = d_op_off d;  vf_fe : d_fe d' = d_fe d;
  vf_repeats : d_repeats d' = d_repeats d;  vf_terse : d_terse d' = d_terse d;  vf_step_max : d_step_max d' = d_step_max d;
  vf_budget : d_budget d' = d_budget d;  vf_steps : d_steps d' = d_steps d;  vf_n_ok : d_n_ok d' = d_n_ok d;
  vf_n_liberr : d_n_liberr d' = d_n_liberr d;  vf_n_skip : d_n_skip d' = d_n_skip d;  vf_saw : d_saw_liberr d' = d_saw_liberr d;
  vf_last_rc : d_last_rc d' = d_last_rc d;  vf_alloc_base : d_alloc_base d' = d_alloc_base d;  vf_digest : d_digest d' = d_digest d;
  vf_rng : d_rng d' = d_rng d;  vf_arena : d_arena d' = d_arena d;  vf_live : d_live d' = d_live d;
  vf_arena_calls : d_arena_calls d' = d_arena_calls d;  vf_h : d_h d' = d_h d;  vf_blocks : d_blocks d' = d_blocks d;
  vf_bits : d_bits d' = d_bits d;  vf_nbits : d_nbits d' = d_nbits d;  vf_sched32 : d_sched32 d' = d_sched32 d;
  vf_alloc_n : d_alloc_n d' = d_alloc_n d;  vf_t : d_t d' = d_t d;
  vf_pc : d_pc d <= d_pc d' <= Z.max (d_pc d) (d_fe d);
  vf_n_chk : d_n_chk d <= d_n_chk d' <= d_n_chk d + c;  vf_n_fail : d_n_fail d <= d_n_fail d' <= d_n_fail d + f;
  vf_out_bytes : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + 239 * k;
  vf_out_written : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
  vf_out : exists new, d_out d' = new ++ d_out d
}.

Lemma vfA_refl : forall k c f d, 0 <= k -> 0 <= c -> 0 <= f -> vfA k c f d d.
Proof. intros k c f d Hk Hc Hf. constructor; try reflexivity; try lia. exists []; reflexivity. Qed.

Lemma vfA_trans : forall k1 c1 f1 k2 c2 f2 d d' d'', vfA k1 c1 f1 d d' -> vfA k2 c2 f2 d' d'' -> 0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
  vfA (k1 + k2) (c1 + c2) (f1 + f2) d d''.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASpPureL ()) [] "#%_=p%1p%2p%3p%4p'2p'3g0000S10Q!s%1g000Ng001_S11g002kS12g0041S13O3S14Q!s%$g0059S15f8f7f6f2f1O5Q15f6f5f4!s5%g006HS16g006dS17f:O2S18Q!s%&5f=f<f;f7f6Q15g007BS19f>f;O2Q19f=f:!s/%<f9O2f8f6O5f4g007_S1:g0089S1;Q10O1g008YS1<Q11Q12Q13fWO4Q!s6/XO4O3Q1:Q!sX,9hS1=!sH0Q!s6/Y!sX+0g00;6S1>!sC0Q!s6/Z!sS0<GS1?!sC0Q!s6/[!sS0=TS1@!sC0Q!s6/\!sS&g00>fS1Ag00?FS1B!sH0Q!s6/]!t,0@VS1C!sC0Q!s6/^!sS0AiS1D!sC0Q!s6/_!sS0C:S1E!sC0Q!s6/`!sS0DJS1F!sC0Q!s6/a!sS0EYS1G!sC0Q!s6/b!sS0FlS1H!sC0Q!s6/c!sS+Ag00H=S1I!sC0Q!s6/d!t$0IRS1J!sC0Q!s6/e!sS0JdS1K!sC0Q!s6/f!sS0L9S1L!sC0Q!s6/g!sS0MJS1M!sC0Q!s6/h!{@,g00NXS1N!sC$0O2S1OO1S1Pg00O8S1Q!s[0Q!s6/i!t@0PHS1R!sC0Q!s6/j!zQ,QWS1Sg00R5S1T!sH0Q!s6/k!tr0SKQ13O1O1S1Ug00TaS1V!sR0Q!s6/l!sb,Q1NQ1SQ1OO2O1S1Wg00UmS1X!sS0Q!s6/m!uN0W>S1Y!sC0Q!s6/n!sS0XMS1Z!sC0Q!s6/o!sS0Y]S1[!sC0Q!s6/p!sS0ZoS1\!sC0Q!s6/q!sS+2g00\AS1]!sC0Q!s6/rO4O3g00]MS1^Q16g00]hS1_!sH,sO4S1`Q!s9/rO4S1aO2Q16Q1ag00_5S1bQ1`!#4U/sO4O2O2O2Q!t$'_RS1c!sG,tO4S1dQ!s9/!t;$e!t$&eQ19Q1dfy!sm2`bS1f!sZ,uO4S1gQ!s9/!t$$h!sm&h!sm$g!sm4b3S1i!sZ,vO4S1jQ!s9/!t$$k!sm&k!sm$jg00cGS1lg00cdS1mg00dBS1nQ!s%'g00dgS1o!s4+eLS1p!zm%qO1!s$,S1rf|!tb%!td-f1S1s!tQ,wO4S1tQ!s9/!tw$u!td&uQ1bQ1tQ1mQ1o!s%X!ti&vO1S1w!tn/!s$7S1x!t~%g00gGS1y!|d$!#;Y$O1S1zQ1z!z9$zg00gaS1{!u-,xO4g00hoS1|!sY'f0Q!sH/yO4O3O3i203newpB0120O2Q15f|f{fzfxfwQ15Q19p+01Af}O2!s2&@f|!#>%$~f{O2fzfxO5fu!~S'0O1!#=b-p+01YO4!s93Z!#3--!sY$=!sF3!s93!#<w,!#=d-!sA&!s93\!sT/?!sA3!s93!#<t,!#=f-!sA&!s93!#<u+A!#=b-!sA&!s93!#<v,!#=c-!sA&!s93!#<w,!#=d-!sA&!s93!#<x,!#=e-!sA&!s93!#<y,!#=f-!sA&!s93c!sT/G!sA3!s93!#<{,!#=h-!sA&!s93e!v`/I!sA3!s93!#<},!#=j-!sA&!s93!#<~,!#=k-!sA&!s93h!sT/L!sA3!s93!#<h,!#=m-!sA&!s93!#<i&Q1P!#=V-!sA&!s93k!t&/R!sA3!s93!#<W+S!#=S-!sA&!s93!#<H+U!#=E-!sA&!s93!#<I+W!#=6-!sA&!s93!#<J,!#=7-!sA&!s9220!sT/Z!sA3!s931!sT/[!sA3!s932!sT/\!sA3!s933!sT+2!#=;-!sA&!s934!sT%^Q16!#=4-p+025O4S1}!s<34O4S1~!#9/%~Q1bQ1}!#3}125!#=K0!#=3-p+026O4S20!s<35O4S21!t#%21Q19Q20p+029!sq1f!s[07O4S22!s<3!t/$3!sq&3!sq$2!sq6i!s[08O4S24!s<3!t/$5!sq&5!sq$4Q1lQ1rp+02<!#<h0!#<P-!t>%4S2!s<4!t7$7!sy&7Q1bQ26Q!#;Y&Q1yQ!#;G,!#:x-p+02:O4Q!#;@:p+02;O4O3O3!#;<&g00iL!#:}$2Bp+02?!#;4&2Ap+02>!s5+@p+02=O!vE$<!t8$g00j[S28!#;D9!tY%<!tL3!s93<O4fPp+01SO6Q!ss/=!ss5=!ss5=!ss4Op+01R!ss&!#;x2!sn%>!sn5>!sn4Np+01Q!sn,?!sn5?!sn5?!sn4Mp+01P!sn,@!sn5@!sn5@!sn4Lp+01O!sn&!#<n2!sn%B!sn5B!sn4Kp+01N!t^,C!sn5C!sn5C!sn4Jp+01M!sn,D!sn5D!sn5D!sn4Ip+01L!sn,E!sn5E!sn5E!sn4Hp+01K!sn,F!sn5F!sn5F!sn4Gp+01J!sn,G!sn5G!sn5G!sn4Fp+01I!sn,H!sn5H!sn5H!sn4Ep+01H!xf,I!sn5I!sn5I!sn4Dp+01G!t^,J!sn5J!sn5J!sn4Cp+01F!sn,K!sn5K!sn5K!sn4Bp+01E!sn,L!sn5L!sn5L!sn4Ap+01D!sn,M!sn5M!sn5M!sn4@p+01C!sn&!#@F2!sn%Q!sn5Q!sn4?p+01B!t^,R!sn5R!sn5R!sn4>p+01A!sn&!#@z22:O4S29!s<3;O4S2:!s<3<O4S2;f=p+01@!sw&!#AE2!tg%V!tg5V!tg4<f~!sk&!#A\2!sk%X!sk5X!sk4;f}!vA,Y!sk5Y!sk5Y!sk4:f|!sk,Z!sk5Z!sk5Z!sk49f{!sk,[!sk5[!sk5[!sk48fz!sk,\!sk5\!sk5\!sk47fy!sk&!#Bw3!sk$]!sk5]!sk46fxO6g00k9S2<!#GN%29Q2:!#DP&g00k`S2=Q29O1S2>Q2=Q2:O1S2?O3S2@g00l>S2A!z3$0!sh%O1Q2=!se%O1!s?$Sg00lc!#EJ%2=f1!sI$f0O1!#Hl&f1f0O3g00m@!s1$2O3i211ypB0121i221x!s1$2S2B!tp$>g00maS2C!sy$>O2Q2:Q2?Q!s7&?O2O<f=O4S2DQ2@Q!uT,;!{W3!sK$E!#G9'2=Q2;O1S2F!s1$EO1S2GO3S2HQ!u]?2BQ2;Q2F!tO'FO2Q2EQ2G!s7'GO2O<!}\%4S2IQ2Hg00n!t\4>O4S2JO1S2KQ16Q17!tT$JO1O2S2LQ2KQ!s+'g00n^S2M!#Gy2!t-$N!#?C2!s<$OO2g00o@S2PQ1^g00oZS2QQ2NQ2OO2!#J2&b!s7'S2RQ2OO3!#Eg'2OQ2N!sO+2RQ2NO3!#E>$b!tU3BO4S2S!tU3!s<$TO2S2U!si$M!#FM2!sG$VQ1xO2S2WQ!tw$Q2QQ!s:&!tr-!sK'XQ1x!tr-1xQ2V!tr,XQ2V!tr%S2Y!tu$!t>1CO4!sn&Z!t_'!u>1DO4S2[!u>3!s<$\O2S2]!tr-[Q2\!tr0!s7%S2^Q2\!vf/\Q2[!tr,^Q2[!tr'_!vi6EO!#DZ3EO4O2S2`!vc9GO4S2a!vO%!tl,a!v`3!s7%S2b!v`5a!tl,bQ2a!xT-!t81HO4S2c!t#&0p-0p-!#v|2!s%/g0106S2dg010VS2eg011BS2fg011nS2g!sI%2WS2h!s1%3@S2iQ!s%1g013_S2jO1O1S2kO1S2lO1S2mO1S2nO1S2oO2S2pQ!sv$Q!sq$Q2lO2S2q!s4'jO2S2rO3S2sO3g014>S2tO2S2uQ2dQ2eQ2f!se1!tJ%oO1S2vO1S2wO2S2x!sJ1nO2S2y!s:1kO2Q2rO3O3S2zO3Q2tO2!t1=w!~F%{Q!sR4u!s/4!sd+{Q!vW'4j!s-%5S!s-%64!#dz$2!t1'vO2S2|O3S2}!sd'y!tS4j!tS%~!u-&O3!u,;!tG&Q2|!s/'qQ2~!sX6ug016RS30Q2eO1!s{'!t'+1;!s>$g0172S31Q10Q!s+4g017PS32!#Q`$9!s;,nS33Q10f6O2S34f9Q!sJ&O4O4S35!s7/f2!s~5Q!sy-!sn$7O2S36O!sp0f4!s|/f1!sa23!s}F8O2S37!s}1S38f5!sb7!sX$9O2S39!tU0!sb0:!ub1O4O4g018LS3!#~M&18jS3<g019NS3=!s;':9S3>g01:XS3?Q3?g01;8S3@g01;XS3AQ!sQ&Q3>Q!sG$Q!sB$<<S3B!sB;`S3C!sB:=DS3D!wr%=oS3EQ10!#lX,n!#l^,3FO1S3GO1S3H!zA$3Ig01>RS3JQ!s^,n!sU+KO2S3L!ul$?9S3MO7Q!tT9Q!tO$!sj'!#o}'!#mp&2S3Ng01?YS3OQ3LO4Q3MO7O7Q!uf9!t3BLg01@@S3PQ3I!sq&!sXBNQ3O!sS,O7O7g01@gS3QQ3?O1Q3<!sd9!wp8!u'Y!v8%pO2S3RQ!w5,qO2S3S!u<I!v{+p!vq%T!uL$S!vlbSQ3PQ3R!sl&g01AIS3U!sX7f;O6S3V!t9%!vXB!tXWI!tX$!zE+!u\&W!v;IW!sc$N!v'-!tpv!|1/oQ3K!|4%X!tw%Y!u5-nQ!s<'Z!u5+!vr9<O6S3[!t~zRQ!|3N!wE%T!v`M!}[A!z[0!sr,!u=]!xw'S3\!xzH!u@,O8S3]O8!s$'g01Am!sf,@O2S3^g01BOf0f2Q2CQ1Ag01CAS3_!#C'%!s6$af0f2O2Q3_O3dg01DM!xZ$7f1O3O4S3`i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#g?$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__x9!s4$>i2?4__p!tL%?i2@4__p!tL%@!#E<C!#Fr'f5f3!#FG&f8f3!#Fc+f3f5!s@-5!#F_%!s_+1!sE-3!sE%!s_&5f1O2f:!#km+f7!t3%6f3f:O2S3a!s@+9!s7%bf=!s9+4f9!sS%9f6!sj%!tQ&9O3S3c!sL&6f!#l@$f7f8O2O2pB1000S3d!s/%!s+>126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0!#n75IO4S3ef1!t|+7!#Kh2JO4S3fO3f3Q3e!se3!sC$g!sY3!s{$h!#LF2!sR$i!s<3!sR$j!tE5HO4S3kQ3ff4f8!#bJ$Bp+01Fp+01^OAi2A7__arith!{;$Ai2B3z38!s3$Bi2C3H!s3&Ci2D3z37!s3$Di2E3H!s3&Ei2F3z36!s3$Fi2G3H!s3&Gi2H3z35!s3$Hi2I3H!s3&Ii2J5cstr1!s5$Ji2K!s5$0!s5$Ki2L4cstr!s4$Li2M?vf_arena_calls2!s?$M!s+%Q!#Wg%IQ2H!#UU-!s+'!#Oc3@O4S3l!#OA$3m!#Of+!s:&!#Of+!sK+n!#Of33l!sO+3nQ3l!#QT%3o!#Oi5AO4S3p!sq&q!}5$MQ2SQ2TO2S3r!#Q7,!s:%!#Pf&UQ2T!#Rr-TQ2S!sD0S!tD's!#Rr5C!#Rr4CO4O2S3t!tQ&!tu2EO4S3u!tu&v!v5-u!v53!sK'w!v55u!v5,wQ3u!to'x!v56F!#VW&3y!t_'_!#TS33z!u;3!s<${O2S3|!tr-zQ3{!tr0!s7%S3}Q3{!tr-3{Q3z!tr,}Q3z!tr'~!s^$k!t>3H!vS$40!#TlF!s%&!#Q?;|!#PY0m!#RY%S41!#Ov&!#Oh,S42!#O_&!#Lq64f4!#Mf7;!#M4%;O2O4S43f;!sG'9f;!#M5,44O4!#OX4!sk,!s6%7!sZ15O4!s716!#OT-!so?6!s^/!sl37!#P0?!uH':O2!s_38f5!s|/S49O4Q!#OE%!#DixoQ1nQ3FO1S4:!#M3%4;!#@o/!#@lEg01DlS4<Q10Q4;!t+'vO2S4=O3!#G'~Q3Z!#Hu0!uF%K!#OP'4>!#FpA=O6O7S4?!#Fp|4;!vhH!w=%!vc%3RQ3TO3S4@!#J`~!#J`&nQ!#T-%4A!vk1nQ3G!vf%!vcB>!vc%B!#Hs`SQ3O!tL'w!tB+S4C!#H~C!#HQG!vy+!s/&TQ4=O3S4D!za-O8O8S4E!#Hh$Q3^Q3`pB2123!s+$4!s+$!#Fh$!#F`$!#FX$!#FP$!#FH$:!#Fx$!#Fp$!#Fh$!#F`&N5__x10!s5$Ni2O!s5$!#Fp$O!#Fv$!#FnJ!s%&^Q16f8f!x%$FQ16f1Q19f8f3!$2t-f:f;O2f<O2S4G!s9&2f:O2S4H!sE$Q19f2f!$61,3bf?O2S4IQ!#Ev'5f6O2S4JQ16f6Q19f5Q19!#F'$S4K!sa%!#F%{N!s+$O!#F5-S4L!#F8$3h!uu%M!s3$ef3O2S4NQ3eQ3g!$812IO4Q3hQ3fQ3iQ3jp+02Lp+02O!sO3HO4!s93J!$#z&!$$#$!#EK,B!y'$A!s+$!s2%C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!#D,$!s+%!#D3A3mQ3oQ!#B[$3rQ3sQ!#A<$3vQ3xQ!#?g$3|Q3~Q!#>#O!#=8J!#<t$!#:F-Of2Q!#<'/!#;J,4!#c{,!#;I'!#=E$O4!#:~~!#a,$!#:v+P!#:vR!#30%4PQ!#:fO!#9C~4P!#9CH!ub$!#956!#53x!#5&$!#4y4Q!}^$4MQ!}J,f!}JCKp+02N!sO3!}J$f!}J4A!}J+D!}J~!}J~!}JZ!}$$!#E:?9O4f;Q!#Fa2!}Y$!#E,{Y!|pZ3Yg01EOS4Q!#mO$F2S4R!uw$rO2S4S!}6%!}8~!}8N3Y!uUIY!#?Z0Q!w|$SQ3T!u@Q!#B2C!#AUt!ty'4D!ty0!#c9+!#3B~!#3B+!#A=M!#A4-!$M5$!#A:&O2Q!#A+$!#@{-!sI&4!sI,!#@y&!#@p0lQ1rQ!#@m&!#@o~!#@o4!#642i!#64BMp+02P!sO3HO!$Pa3J!$?t&Bp+01C!#64~!#64E2MQ!#\:%!#XL,p!#Z@-3q!#Z54p!sD/3p!#fK&XQ10Q2WQ2YQ!$1T%]Q2_Q!$/\$!#6zO!#X82pQ!#Wz'S4T!$%O<yQ2s!$%D'S4U!sP&!s/,T!s/3!sk6!$'1-!$+x$4V!$&qCxQ4V!$&f24TQ!$&aA!#9965f9Q38!#YB$3Q10!|6$!#Xe@!$&}%Q36!$$20!$$[/3!s[25!sk5:!#DCK!#{RPV!#D]L!s%&v!$mF'2S4WQ3OQ!#:/%xO2S4X!#7f,!#9?U4XQ3PQ!#WA,!sS@!tL%>!#7-+!#UbDA!#;:oJQ!ug+!sSBT!ty$!v<h!#~B'!tAG!sS+!#Xxz4>!#@hTW!#={K!#J,]!yZJ!u5%T!t`~!#}I&4A!t`+!$#-/]!#>}~!#>qL2PQ1^f9!#w+&!#9Q2!#w,$!#wH%7!#xs3!#:6,f3!sb4!#v-+3f1!sb&!#xf&3O2Q!#xw&3a!#Z5$5!#Yg,>O2Q!#x<~!#x<'4MQ2QQ3e!uA$f5Q3e!#?0-f7Q2cQ3gf6f8!$Vj%!#v^-!wn$!#>_r!$hA@<O4S4Y!$hD?=!$hD-!su3!sbB>O4S4Z!se,O2fr!sc-Z!sc@?O4S4[!#<>$!tD2[!s_@@O4S4\!u'>\!se@BO4S4]O3S4^!u--4!vb<AO4Q4^O3g01FU!w3?CO4S4_!tJ@EO4S4`!u1/!sS,1f5O3S4ag01FoS4b!t0$!sE-Q4_O3!tK+f!sb/!sN/2f6O3Q4`O3S4cO3i2P1l!t;$PS4dQ!s}45!tq3DO4S4eO3S4f!u`-!t-/0O3Q4c!u9&P!sy4Q4aQ!sg%gQ4dQ2C!wZ$gO2!uD2f!vq$GM!uw/Q4eO4O6Q4_f!s,$]f0O6O4i2Q2E!$-N$Qi2R2n!s2%R!$Wc$n20010!s#$121122000i2S2E!#gD$Si2T2n!s2%T!sX=OVi2U7vf_out!sS%Ui2V?!s7%_writte!sl&Vi2W=!s?&bytes!s=%Wi2X:vf_n_fail!s:%Xi2Y9!s:$chk!s9%Yi2Z6vf_pc!s6%Zi2[5vf_!tD&[i2\;vf_alloc_!t@&\i2]:vf_sched3!$2Z$]i2^!t%$bit!tP&^i2_8vf_!s8,_i2`:vf_block!s:&`i2a5vf_h!s5%ai2b!$&11!s?%bi2c8vf_live!s8%ci2d9!sQ'!s9%di2e7vf_rng!s7%ei2f:vf_diges!uJ&fi2g>!uJ+bas!sv&gi2h;vf_last_r!v-&hi2i7vf_saw!s7%ii2j!vv%ski!$4S%ji2k<!s:$liberr!s<%ki2l8!s<$o!w3&li2m9vf_step!uM&mi2n!v1$udge!to&ni2o<!sM&_ma!$7-%oi2p9vf_ter!u$'pi2q;vf_repea!w''qi2r6vf_f!sK&ri2s:vf_op_off!s:%si2t7vf_cf!vF&ti2u8vf_pro!s8&ufPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>!%K{%:f9!%Lh%5f4f3f2!{A$Qi2v7!s|&i2w6!t@%i2x9!t^+i2y5!t{$i2z:!uA,i2{8!ub'i2|;!v+-i2}9!vO+i2~8!vo'i307!w5&i31;!wV-i329!wy+i336!x?%i34:!x^,i35=!y+0i369!yQ+i376!yo%i388!z4'i397!zR&i3:>!zv1i3;4vf_hi3<9!{[+i3=7!{z&i3>8!|@'i3?!|`,2i3@:!}',i3A4vf_ti3B5!}`$i3C8!}|'i3D9!~D+i3E<!~h/i3F>!#390i3G6!s8%n5!#3x$!#4#%Q112v12w12x12y12z12{12|12}12~13013113213313413513613713813913:13;13<13=13>13?13@13A13B13C13D13E13F13Gi3H!#5&%0pB013Hi3I!#5&1!s?%Ii3J!#5&/!s=%Ji3K!#5&+!s:%Ki3L!#5&'!s9%Li3M!#5&$!s6%Mi3N5vf_!tD&Ni3O!#5&,!s;%Oi3P!wH,3!s:$Pi3Q!#5&'!sM%Qi3R!#5&&!s8%Ri3S!#5&+!s:%Si3T5vf_h!s5%Ti3U!#5&1!s?%Ui3V!#5&&!s8%Vi3W!#5&'!s9%Wi3X!#5&%!s7%Xi3Y!#5&+!s:%Yi3Z!#5&0!s>%Zi3[!#5&,!s;%[i3\!#5&%!s7%\i3]!#5&+!s:%]i3^!#5&-!s<%^i3_!#5&&!s8%_i3`!#5&'!s9%`i3a!#5&+!s:%ai3b!#5&-!s<%bi3c!#5&'!s9%ci3d!#5&,!s;%di3e!#5&$!s6%ei3f!#5&+!s:%fi3g!#5&%!s7%gi3h!#5&&!s8%h!#5&f!|G~!|G>i2Hf!u:$ii3j2Hc!s2$ji3k2Hk!s2$ki3l1B!s1$li3m1A!s1$mi3n3d''!s3$ni3o2d!s2%oi3p1d!s1$pi3q2f2!s2$qi3r2c!s2%ri3s2k!s2%si3t2!#93$3ti3u2!#;e$3ui3v2!#:|$3vo").
Qed.

Lemma vfA_mono : forall k c f k' c' f' d d', vfA k c f d d' -> k <= k' -> c <= c' -> f <= f' -> vfA k' c' f' d d'.
Proof. intros k c f k' c' f' d d' A Hk Hc Hf. destruct A; constructor; auto; lia. Qed.

(** [dinv] along a VM frame: only headroom for the bumped counters is needed *)
Lemma dinv_vfA : forall k c f d d', dinv d -> vfA k c f d d' -> 0 <= k -> 0 <= c -> 0 <= f ->
  d_out_bytes d + 239 * k < 2^63 -> d_n_chk d + c < 2^63 -> d_n_fail d + f < 2^63 -> dinv d'.
Proof.
  intros k c f d d' [W L A H00 HBY HID] V Hk Hc Hf Ho Hn Hnf. destruct V. destruct W.
  constructor; [constructor| | | | |]; try congruence; try lia.
  all: rewrite ?vf_prog0, ?vf_op_off0, ?vf_fe0; lia.
Qed.

Lemma vnote_updA_vf : forall L line (d0 : DS), Z.of_N (N.pred (DSL_LINE_MAX L)) <= 239 -> Z.of_N (DSL_OUT_MAX L) <= 262144 ->
  vfA 1 0 0 d0 (vnote_updA L false line d0).
Proof.
  intros L line d0 HL HO. pose proof (zlength_note_clip L line) as Hn.
  assert (Hn0 : 0 <= zlength (note_clip L line)) by (unfold zlength; lia).
  unfold vnote_updA. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N].
  destruct d_terse; cbn -[note_clip Z.add Z.of_N].
  - constructor; cbn -[note_clip Z.add Z.of_N]; try reflexivity; try lia. exists []; reflexivity.
  - destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX L)) (d_out_written + zlength (note_clip L line))).
    + constructor; cbn -[note_clip Z.add Z.of_N]; try reflexivity; try lia. exists []; reflexivity.
    + constructor; cbn -[note_clip Z.add Z.of_N]; try reflexivity; try lia. eexists [_]; reflexivity.
Qed.

Lemma Lz_line_239A : Z.of_N (N.pred (DSL_LINE_MAX Lz)) <= 239.
Proof. cbv. discriminate. Qed.
Lemma Lz_out_maxA : Z.of_N (DSL_OUT_MAX Lz) <= 262144.
Proof. cbv. discriminate. Qed.

(* ===================================================================== *)
(** ** The loop invariant and one frame *)
(* ===================================================================== *)
Definition FRAME_OUT_A : Z := 239 * 81.     (** bytes one frame adds to out_bytes at most: 17 VM lines or 64 arm lines *)
Definition NB_MAX_A : Z := 2^30.            (** the schedule tick counter entering a repeat stays below this *)

(** what the glue knows at the loop head, beyond [dinv]: headroom accounting by the frame budget *)
Record LInvA (nb : Z) (d : DS) : Prop := mkLInvA {
  li_dinv : dinv d;
  li_nb : 0 <= nb <= NB_MAX_A;
  li_step_max : d_step_max d <= 65536;
  li_alloc_n : d_alloc_n d <= nb + ARM_TICKS_MAX * d_budget d;
  li_out_bytes : d_out_bytes d <= FRAME_OUT_A * d_budget d;
  li_n_chk : d_n_chk d <= d_budget d;
  li_n_fail : d_n_fail d <= d_budget d
}.

Ltac dinv_byA Hd :=
  let W := fresh "W" in
  destruct Hd as [W ?L ?A ?H00]; destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.

Lemma dinv_hdrA : forall (d : DS) raw p fe, dinv d -> hdrZ (d_prog d) (d_pc d) = (raw, p, fe) -> 0 <= d_pc d < zlength (d_prog d) ->
  dinv (sd_fe (sd_pc (sd_op_off d (d_pc d)) p) fe) /\ 0 <= raw < 256.
Proof.
  intros d raw p fe Hd E Hpc. pose proof (hdrZ_pc (d_prog d) (d_pc d) Hpc (vw_prog _ (di_wf _ Hd))) as Hh. rewrite E in Hh.
  split; [| lia]. dinv_byA Hd.
Qed.

Lemma dinv_bumpA : forall d : DS, dinv d -> d_budget d < d_step_max d -> dinv (sd_budget (sd_nbits d 0) (d_budget d + 1)).
Proof. intros d Hd Hb. dinv_byA Hd. Qed.

Lemma dinv_stepsA : forall d : DS, dinv d -> d_steps d < d_budget d -> dinv (sd_steps d (d_steps d + 1)).
Proof. intros d Hd Hb. dinv_byA Hd. Qed.

Lemma dinv_pcfeA : forall d : DS, dinv d -> dinv (sd_pc d (d_fe d)).
Proof. intros d Hd. dinv_byA Hd. Qed.

Lemma norm_rc_casesA : forall r, norm_rc r = 0 \/ norm_rc r = 1 \/ norm_rc r = 2.
Proof.
  intros r. unfold norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP. destruct (Z.eqb_spec r 0); [subst; cbn; lia|].
  destruct (Z.eqb_spec r 1); [subst; cbn; lia|]. cbn. lia.
Qed.

Lemma accountD_eqA : forall opn r, @accountD PStateA aptrA DslZlib.zt DslZlib.zobj opn r = modify (account_funA opn r).
Proof. reflexivity. Qed.

Lemma dinv_accountA : forall (d : DS) opn r, dinv d ->
  d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
  dinv (account_funA opn r d).
Proof.
  intros d opn r Hd H1 H2 H3. unfold account_funA.
  pose proof (fnv_fold_range [opn; norm_rc r] (d_digest d) (vw_digest _ (di_wf _ Hd))) as Hdg.
  destruct (norm_rc_casesA r) as [E|[E|E]]; rewrite E in *; cbn -[fnv_fold Z.add Z.lt Z.le Z.pow]; dinv_byA Hd.
  all: apply fnv_step_range.
Qed.

Lemma account_frameA : forall (d : DS) opn r,
  let d' := account_funA opn r d in
  d_budget d' = d_budget d /\ d_step_max d' = d_step_max d /\ d_prog d' = d_prog d /\ d_alloc_n d' = d_alloc_n d
  /\ d_out_bytes d' = d_out_bytes d /\ d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_fe d' = d_fe d /\ d_pc d' = d_pc d.
Proof.
  intros d opn r. unfold account_funA. destruct (norm_rc_casesA r) as [E|[E|E]]; rewrite E; cbn -[fnv_fold]; destruct d; cbn;
    repeat split; reflexivity.
Qed.

Lemma l0_dA_eq : forall d, l0_dA d = (fst (hdr_dA d), sd_budget (sd_nbits (snd (hdr_dA d)) 0) (d_budget (snd (hdr_dA d)) + 1)).
Proof. intros d. unfold l0_dA. destruct (hdr_dA d); reflexivity. Qed.
Lemma hdr_dA_eq : forall d, hdr_dA d = (let '(raw, p, fe) := hdrZ (d_prog d) (d_pc d) in (raw, sd_fe (sd_pc (sd_op_off d (d_pc d)) p) fe)).
Proof. reflexivity. Qed.

(** what the loop head establishes (pure) *)
Lemma l0_factsA : forall nb d, LInvA nb d -> loop_live d = true ->
  let raw := fst (l0_dA d) in let d2 := snd (l0_dA d) in
  0 <= raw < 256 /\ dinv d2 /\ vroomA d /\ vroomA d2
  /\ d_budget d2 = d_budget d + 1 /\ d_step_max d2 = d_step_max d /\ d_prog d2 = d_prog d /\ d_cfg d2 = d_cfg d
  /\ d_repeats d2 = d_repeats d /\ d_terse d2 = d_terse d /\ d_steps d2 = d_steps d /\ d_n_ok d2 = d_n_ok d
  /\ d_n_liberr d2 = d_n_liberr d /\ d_n_skip d2 = d_n_skip d /\ d_alloc_n d2 = d_alloc_n d /\ d_out_bytes d2 = d_out_bytes d
  /\ d_n_chk d2 = d_n_chk d /\ d_n_fail d2 = d_n_fail d /\ d_h d2 = d_h d /\ d_t d2 = d_t d /\ d_blocks d2 = d_blocks d
  /\ d_arena d2 = d_arena d /\ d_sched32 d2 = d_sched32 d /\ d_pc d < d_pc d2 /\ d_pc d2 <= d_fe d2 <= zlength (d_prog d)
  /\ d_budget d < d_step_max d.
Proof.
  intros nb d HLI Hlive. destruct HLI as [Hd Hnb Hsm Han Hob Hnc Hnf].
  unfold loop_live in Hlive. apply andb_prop in Hlive. destruct Hlive as [Hpc Hbud]. apply Z.ltb_lt in Hpc. apply Z.ltb_lt in Hbud.
  pose proof (di_wf _ Hd) as W. pose proof (vw_cur _ W) as Hcur.
  rewrite l0_dA_eq. cbn [fst snd]. rewrite hdr_dA_eq.
  destruct (hdrZ (d_prog d) (d_pc d)) as [[raw p] fe] eqn:E.
  pose proof (dinv_hdrA d raw p fe Hd E ltac:(lia)) as [Hd1 Hraw].
  pose proof (hdrZ_pc (d_prog d) (d_pc d) ltac:(lia) (vw_prog _ W)) as Hh. rewrite E in Hh. cbn [fst snd].
  split; [exact Hraw|]. split; [apply dinv_bumpA; [exact Hd1| cbn; lia]|].
  destruct W. unfold vroomA, FRAME_OUT_A in *. cbn. repeat split; try reflexivity; try lia.
Qed.

(** after a VM frame: the loop invariant at pc := frame_end *)
Lemma vop_factsA : forall nb d d3, LInvA nb d -> loop_live d = true -> vfA 17 1 1 (snd (l0_dA d)) d3 ->
  LInvA nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
  /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
Proof.
  intros nb d d3 HLI Hlive V. pose proof (l0_factsA nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  destruct HLI as [Hd Hnb Hsm Han Hob Hnc Hnf].
  assert (Hd3 : dinv d3).
  { eapply (dinv_vfA 17 1 1 _ d3 Hd2 V); try lia; unfold vroomA in Hvr2; lia. }
  destruct V. split; [| repeat split; cbn; congruence].
  constructor; cbn; unfold ARM_TICKS_MAX, FRAME_OUT_A in *; try lia. apply dinv_pcfeA. exact Hd3.
Qed.

(** a library frame's preconditions *)
Lemma fl_preA : forall nb d, LInvA nb d -> loop_live d = true ->
  let d2 := snd (l0_dA d) in
  d_steps d2 + 1 <= d_budget d2 /\ d_n_ok d2 < d_budget d2 /\ d_n_liberr d2 < d_budget d2 /\ d_n_skip d2 < d_budget d2
  /\ dinv (sd_steps d2 (d_steps d2 + 1)) /\ arm_room (sd_steps d2 (d_steps d2 + 1)).
Proof.
  intros nb d HLI Hlive. pose proof (l0_factsA nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  destruct HLI as [Hd Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W. destruct W. cbv zeta.
  assert (Hd3 : dinv (sd_steps (snd (l0_dA d)) (d_steps (snd (l0_dA d)) + 1))) by (apply dinv_stepsA; [exact Hd2| lia]).
  unfold arm_room, ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX, FRAME_OUT_A, NB_MAX_A in *. cbn.
  split; [lia| split; [lia| split; [lia| split; [lia| split; [exact Hd3| lia]]]]].
Qed.

(** ... and after it, the loop invariant at pc := frame_end *)
Lemma fl_factsA : forall nb d raw d3, LInvA nb d -> loop_live d = true ->
  fl_relA raw (sd_steps (snd (l0_dA d)) (d_steps (snd (l0_dA d)) + 1)) d3 ->
  LInvA nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
  /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
Proof.
  intros nb d raw d3 HLI Hlive (r & d4 & Hr & Hd4 & AF & ->).
  pose proof (l0_factsA nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  pose proof (fl_preA nb d HLI Hlive) as (P1 & P2 & P3 & P4 & P5 & P6).
  destruct HLI as [Hd Hnb Hsm Han Hob Hnc Hnf].
  destruct AF. cbn in *.
  pose proof (account_frameA d4 raw r) as AFr. cbv zeta in AFr. destruct AFr as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9).
  assert (Hd5 : dinv (account_funA raw r d4)) by (apply dinv_accountA; [exact Hd4| lia| lia| lia]).
  split; [| rewrite ?C1, ?C2, ?C3; repeat split; try congruence].
  - constructor; cbn; rewrite ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7; unfold ARM_TICKS_MAX, FRAME_OUT_A, ARM_OUT_MAX, ARM_NOTES_MAX in *; try lia.
    apply dinv_pcfeA. exact Hd5.
  - unfold account_funA. destruct (norm_rc_casesA r) as [En|[En|En]]; rewrite En; cbn; congruence.
  - unfold account_funA. destruct (norm_rc_casesA r) as [En|[En|En]]; rewrite En; cbn; congruence.
  - unfold account_funA. destruct (norm_rc_casesA r) as [En|[En|En]]; rewrite En; cbn; congruence.
Qed.

Lemma LInvA_nb_mono : forall nb nb' d, LInvA nb d -> nb <= nb' <= NB_MAX_A -> LInvA nb' d.
Proof. intros nb nb' d [A1 A2 A3 A4 A5 A6 A7] H. constructor; try assumption; lia. Qed.

(* ===================================================================== *)
(** ** What the post-loop part of a repeat keeps *)
(* ===================================================================== *)
Record pkeepA (d0 d : DS) : Prop := mkPkeepA {
  pk_alloc_n : d_alloc_n d = d_alloc_n d0;  pk_arena : d_arena d = d_arena d0;  pk_prog : d_prog d = d_prog d0;  pk_cfg : d_cfg d = d_cfg d0;
  pk_repeats : d_repeats d = d_repeats d0;  pk_terse : d_terse d = d_terse d0;  pk_step_max : d_step_max d = d_step_max d0;
  pk_sched32 : d_sched32 d = d_sched32 d0 }.
Lemma pkeepA_refl : forall d, pkeepA d d.  Proof. intros d; constructor; reflexivity. Qed.
Lemma pkeepA_trans : forall d0 d1 d2, pkeepA d0 d1 -> pkeepA d1 d2 -> pkeepA d0 d2.
Proof. intros d0 d1 d2 [A1 A2 A3 A4 A5 A6 A7 A8] [B1 B2 B3 B4 B5 B6 B7 B8]; constructor; congruence. Qed.

Lemma hclear_relA_pkeep : forall i d d', hclear_relA i d d' -> pkeepA d d' /\ length (d_h d') = length (d_h d)
  /\ nthN i (d_h d') h_empty = h_empty /\ (forall j, j <> i -> nthN j (d_h d') h_empty = nthN j (d_h d) h_empty).
Proof.
  intros i d d' HR. pose proof (hclear_relA_slots i d d' HR) as (S1 & S2 & S3).
  split; [| auto]. destruct HR as [[_ ->]|[_ [E _]]]; [apply pkeepA_refl|]. rewrite E. destruct d; constructor; reflexivity.
Qed.
Lemma td1_relA_pkeep : forall k i d d', td1_relA k i d d' -> pkeepA d d' /\ length (d_h d') = length (d_h d).
Proof.
  intros k i d d' HR. unfold td1_relA in HR. destruct (h_kind (nthN i (d_h d) h_empty) =? k).
  - pose proof (hclear_relA_pkeep i d d' HR) as (A & B & _). auto.
  - subst d'. split; [apply pkeepA_refl| reflexivity].
Qed.

Lemma dinv_sd_tA : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.

(* ===================================================================== *)
(** ** The repeat: init (fresh V + dsl_begin), body *)
(* ===================================================================== *)
(** what the caller of target_run guarantees about config and payload *)
Record inputs_okA (config payload : list Z) : Prop := mkInputsOkA {
  io_cfg : Forall (fun b => 0 <= b < 256) config;  io_pay : Forall (fun b => 0 <= b < 256) payload;
  io_cfg_len : zlength config < 2^27;  io_pay_len : zlength payload < 2^27 }.

Definition step_max_okA (step_max : Z) : Prop := step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536.

(** the process-global part of the D-invariant that crosses repeats *)
Record ginvA (nb : Z) (d : DS) : Prop := mkGinvA {
  gi_h : slots_emptyA d;
  gi_sched32 : 0 <= d_sched32 d < 2^32;
  gi_alloc_n : 0 <= d_alloc_n d <= nb;
  gi_nb : 0 <= nb /\ nb + 2^23 <= NB_MAX_A }.

Lemma lxor_byte_u64A : forall a b, 0 <= a < 2^64 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 2^64.
Proof.
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NE]; [lia|].
  assert (Hl : Z.log2 (Z.lxor a b) <= Z.max (Z.log2 a) (Z.log2 b)) by (apply Z.log2_lxor; lia).
  assert (Z.log2 a < 64) by (destruct (Z.eq_dec a 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  assert (Z.log2 b < 64) by (destruct (Z.eq_dec b 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia| lia].
Qed.

Lemma seed_of_rangeA : forall c1, 0 <= c1 < 256 -> 0 <= seed_of c1 < 2^64.
Proof.
  intros c1 Hc. unfold seed_of. pose proof (lxor_byte_u64A 0x9E3779B97F4A7C15 c1 ltac:(lia) Hc).
  destruct (Z.lxor _ _ =? 0); lia.
Qed.

(** an arena grant keeps the D-invariant *)
Lemma dinv_zalloc_pushA : forall (d : DS) n p, dinv d -> zalloc_okA Lz n d = true -> dinv (zalloc_pushA Lz n p d).
Proof.
  intros d n p Hd Hok. unfold zalloc_okA in Hok. apply andb_prop in Hok. destruct Hok as [H1 H2].
  apply negb_true_iff in H1. apply negb_true_iff in H2. apply N.ltb_ge in H1. apply N.ltb_ge in H2. cbn in H1, H2.
  pose proof (vw_live _ (di_wf _ Hd)) as HL.
  unfold zalloc_pushA. cbn -[Z.add Z.of_N N.add].
  destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn -[Z.add Z.of_N N.add] in *; try assumption; try lia.
  - rewrite L. unfold arena_total. lia.
  - constructor; [cbn; lia| exact A].
Qed.

(** the repeat prologue's result *)
Definition rinit_postA (nb : Z) (config payload : list Z) (repeats : Z) (terse : bool) (step_max : Z) (d' : DS) : Prop :=
  LInvA nb d' /\ d_budget d' = 0 /\ d_step_max d' = step_max /\ d_prog d' = payload /\ d_cfg d' = config /\ d_repeats d' = repeats
  /\ d_terse d' = terse /\ loop_live d' = (0 <? zlength payload) && (0 <? step_max).

Lemma step_max_of_scaleA : forall c0, step_max_okA (Z.shiftl (Z.of_N (DSL_STEPS Lz)) (2 * ((c0 / 8) mod 4))).
Proof.
  intros c0. unfold step_max_okA. pose proof (Z.mod_pos_bound (c0 / 8) 4 ltac:(lia)) as Hm.
  assert (E : (c0/8) mod 4 = 0 \/ (c0/8) mod 4 = 1 \/ (c0/8) mod 4 = 2 \/ (c0/8) mod 4 = 3) by lia.
  destruct E as [E|[E|[E|E]]]; rewrite E; cbn; auto.
Qed.

Section PureL.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  Lemma dinv_freshA : forall config payload repeats terse step_max out arena_calls t nb (d : DS),
    inputs_okA config payload -> 1 <= repeats <= 4 -> step_max_okA step_max -> ginvA nb d -> d_blocks d = [] ->
    dinv (fresh_dstate TGT config payload repeats terse step_max out (d_sched32 d) (d_alloc_n d) arena_calls (d_blocks d) t).
  Proof.
    intros config payload repeats terse step_max out arena_calls t nb d [C P CL PL] Hr Hs [GH GS GA GNB] HB0.
    unfold step_max_okA in Hs.
    pose proof (seed_of_rangeA (nth 1 config 0)) as SR.
    assert (Hc1 : 0 <= nth 1 config 0 < 256).
    { destruct (nth_in_or_default 1 config 0) as [Hin| ->]; [| lia]. rewrite Forall_forall in C. apply C. exact Hin. }
    specialize (SR Hc1).
    unfold NB_MAX_A in GNB.
    constructor; [constructor| | | | |]; cbn; try assumption; try lia.
    - unfold zlength. lia.
    - unfold DSL_NONE. lia.
    - unfold fnv_basis. lia.
    - rewrite repeatN_repeat, repeat_length. reflexivity.
    - rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. cbn. lia.
    - constructor.
    - rewrite repeatN_repeat. apply Forall_forall. intros e He _. apply repeat_spec in He. exact He.
    - rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. apply hbytes_ok_empty.
    - rewrite HB0. apply ids_ok_nil.
  Qed.

  (** V.arena = NULL; V.live = 0; then the summary line *)
  Definition summary_stateA (rep : Z) (d0 : DS) : DS :=
    let d5 := sd_live (sd_arena d0 []) 0 in sd_out d5 (summary_lineD TGT rep d5 :: d_out d5).

  Lemma dinv_summaryA : forall rep d, dinv d -> dinv (summary_stateA rep d).
  Proof.
    intros rep d [W L A H00 HBY HID]. unfold summary_stateA. destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.
    all: constructor.
  Qed.
End PureL.
