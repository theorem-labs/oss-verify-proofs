(* g-residue (inflate() G6 case G, the model side,           ): the hooked call's granted result (A_infwWm.kfWA at a
   Some) against the machine's state after updatewindow (the UWC socket r4 names it: uw_core over uw_fresh at the
   leave's state, any garbage):
   - SEQ_transW: SEQ is transitive (every liveness test reads the core: mode, flags, wrap);
   - uw_fieldsW, uw_iset_totalW, uw_iset_checkW, uw_sL_commW: updatewindow's fresh window and copy commute with the
     leave's totals and check (InflA's leave runs the tail before updatewindow, inflate.c after);
   - w_grant_modelA: the granted result's state is a SEQ twin's of that machine state, its return record the leave's
     (cL at retv); the twin's grant is J6A's (InflA_CallWb's), and both grants carry the same block (SEQ_INFL16G). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Inflate InflateArms InflateHead GzHeader Prog HarnessFacts InflateInvApi InflateHmBridge InflateIeq InflateIeqApi InflateIeqHarness InflateIeq16 InflateCarDef InflateInvCall InflateArms InflateCarInflate InflateResFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiInflHmU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require ZiInflDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiSeqR ZiKeepRq.   (* zlib 1.4: the requested pair (w_grant_rqp*A) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepQ.               (* ihm_rq: the hooked inflate keeps the pair *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWm ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZHooksD.   (* LAST *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_infwWGm () := KReplay.lz_vm "##GEI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tLe6ZIface3arrC!t:+4Init5Logic8eq_ind_rC!u`r9is_windowI!tF72eq!ut/!s@$9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3leb!u#s8is_wsize!t#s:iset_total!t%ywhav!u+zwnext!t%s;!t%%!y3$!{Im8arr_blitK!|b?1!yj=subC!zO<negb!sa=eqb!u?m6wrap32!{c>t!{cy!xZw!t#$!z^$!uE<addK!#3%:1C<!t^T4D17b3DUA3Tr22Zi9A_infwWGm:to!|<&W!s~p=tot_!#3E&!t%z!u+~next!t%q>!t%'!~B$W!x3v!u&u;!s~$!u#v8uw_restW!#7Ixcheck!w$qchk!z/xchk!|5{!t%'!u+~!|5v!t%'!|5w!x3$!|5v!s~$!u#%".
Open Scope Z_scope.

Module HB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateHmBridge.
#[local] Transparent InflateArms.UPDATE_CHECK_bytes.
Create HintDb totdb.
Create HintDb chkdb.

(** ** SEQ is transitive *)
Lemma SEQ_transW : forall s1 s2 s3, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ s2 s3 -> InflateIeq.SEQ s1 s3.
Proof.
  intros s1 s2 s3 H12 H23. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct H12 as (C12 & K12 & L12 & O12 & Wa12 & X12 & LB12 & DB12 & DY12 & AL12 & AW12 & AC12 & AWi12 & LL12 & CL12
                   & CO12 & WI12 & WD1 & SY12).
  destruct H23 as (C23 & K23 & L23 & O23 & Wa23 & X23 & LB23 & DB23 & DY23 & AL23 & AW23 & AC23 & AWi23 & LL23 & CL23
                   & CO23 & WI23 & WD2 & SY23).
  pose proof C12 as C12'. unfold InflateIeq.icoreq in C12'.
  injection C12' as Em _ Ewr _ Efl _ _ _ _ _ Ewh _ _ _ _ _ _ Ene _ _ _.
  assert (ECK : InflateIeq.live_check s2 = InflateIeq.live_check s1)
    by (unfold InflateIeq.live_check; cbv zeta; rewrite Em, Efl, Ewr; reflexivity).
  assert (ELL : InflateIeq.live_length s2 = InflateIeq.live_length s1)
    by (unfold InflateIeq.live_length; cbv zeta; rewrite Em, Efl; reflexivity).
  split; [rewrite C23; exact C12|].
  split; [intros H; rewrite (K23 ltac:(rewrite ECK; exact H)); exact (K12 H)|].
  split; [intros H; rewrite (L23 ltac:(rewrite ELL, Em; exact H)); exact (L12 H)|].
  split; [intros H; rewrite (O23 ltac:(rewrite Em; exact H)); exact (O12 H)|].
  split; [intros H; rewrite (Wa23 ltac:(rewrite Em; exact H)); exact (Wa12 H)|].
  split; [intros H; rewrite (X23 ltac:(rewrite Em; exact H)); exact (X12 H)|].
  split; [intros H; rewrite (LB23 ltac:(rewrite Em; exact H)); exact (LB12 H)|].
  split; [intros H; rewrite (DB23 ltac:(rewrite Em; exact H)); exact (DB12 H)|].
  split.
  { intros H. destruct (DY12 H) as (A1 & A2 & A3 & A4). destruct (DY23 ltac:(rewrite Em; exact H)) as (B1 & B2 & B3 & B4).
    rewrite B1, B2, B3, B4. split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact A4]. }
  split; [rewrite AL23; exact AL12|]. split; [rewrite AW23; exact AW12|]. split; [rewrite AC23; exact AC12|].
  split; [rewrite AWi23; exact AWi12|].
  split.
  { intros H j Hj. assert (EH : is_have s2 = is_have s1).
    { destruct (DY12 ltac:(unfold InflateIeq.live_dyn; rewrite H; reflexivity)) as (_ & _ & _ & E). exact E. }
    rewrite (LL23 ltac:(rewrite Em; exact H) j ltac:(rewrite EH; exact Hj)). exact (LL12 H j Hj). }
  split.
  { intros H i Hi0 Hi. assert (EH : is_have s2 = is_have s1).
    { destruct (DY12 ltac:(unfold InflateIeq.live_dyn; rewrite H; cbv; reflexivity)) as (_ & _ & _ & E). exact E. }
    rewrite (CL23 ltac:(rewrite Em; exact H) i Hi0 ltac:(rewrite EH; exact Hi)). exact (CL12 H i Hi0 Hi). }
  split.
  { intros H i Hi. rewrite (CO23 ltac:(rewrite Em; exact H) i ltac:(rewrite Ene; exact Hi)). exact (CO12 H i Hi). }
  split; [intros i Hi; rewrite (WI23 i ltac:(rewrite Ewh; exact Hi)); exact (WI12 i Hi)|].
  split; [exact WD1|].
  intros H. rewrite (SY23 ltac:(rewrite Em; exact H)). exact (SY12 H).
Qed.

(** ** updatewindow's fresh window and copy against the leave's totals and check (InflateHmBridge.uw_core_len's
    method: setters of other fields commute by conversion, the window tests read through) *)
Lemma tot_wsizeW : forall s t v, iset_wsize (iset_total s t) v = iset_total (iset_wsize s v) t. Proof. reflexivity. Qed.
Lemma tot_whaveW : forall s t v, iset_whave (iset_total s t) v = iset_total (iset_whave s v) t. Proof. reflexivity. Qed.
Lemma tot_wnextW : forall s t v, iset_wnext (iset_total s t) v = iset_total (iset_wnext s v) t. Proof. reflexivity. Qed.
Lemma tot_windowW : forall s t v, iset_window (iset_total s t) v = iset_total (iset_window s v) t. Proof. reflexivity. Qed.
Lemma tot_is_wsizeW : forall s t, is_wsize (iset_total s t) = is_wsize s. Proof. reflexivity. Qed.
Lemma tot_is_wbitsW : forall s t, is_wbits (iset_total s t) = is_wbits s. Proof. reflexivity. Qed.
Lemma tot_is_whaveW : forall s t, is_whave (iset_total s t) = is_whave s. Proof. reflexivity. Qed.
Lemma tot_is_wnextW : forall s t, is_wnext (iset_total s t) = is_wnext s. Proof. reflexivity. Qed.
Lemma tot_is_windowW : forall s t, is_window (iset_total s t) = is_window s. Proof. reflexivity. Qed.
#[local] Hint Rewrite tot_wsizeW tot_whaveW tot_wnextW tot_windowW tot_is_wsizeW tot_is_wbitsW tot_is_whaveW
  tot_is_wnextW tot_is_windowW : totdb.
Lemma chk_wsizeW : forall s t v, iset_wsize (iset_check s t) v = iset_check (iset_wsize s v) t. Proof. reflexivity. Qed.
Lemma chk_whaveW : forall s t v, iset_whave (iset_check s t) v = iset_check (iset_whave s v) t. Proof. reflexivity. Qed.
Lemma chk_wnextW : forall s t v, iset_wnext (iset_check s t) v = iset_check (iset_wnext s v) t. Proof. reflexivity. Qed.
Lemma chk_windowW : forall s t v, iset_window (iset_check s t) v = iset_check (iset_window s v) t. Proof. reflexivity. Qed.
Lemma chk_is_wsizeW : forall s t, is_wsize (iset_check s t) = is_wsize s. Proof. reflexivity. Qed.
Lemma chk_is_wbitsW : forall s t, is_wbits (iset_check s t) = is_wbits s. Proof. reflexivity. Qed.
Lemma chk_is_whaveW : forall s t, is_whave (iset_check s t) = is_whave s. Proof. reflexivity. Qed.
Lemma chk_is_wnextW : forall s t, is_wnext (iset_check s t) = is_wnext s. Proof. reflexivity. Qed.
Lemma chk_is_windowW : forall s t, is_window (iset_check s t) = is_window s. Proof. reflexivity. Qed.
#[local] Hint Rewrite chk_wsizeW chk_whaveW chk_wnextW chk_windowW chk_is_wsizeW chk_is_wbitsW chk_is_whaveW
  chk_is_wnextW chk_is_windowW : chkdb.

(*           SPEED (r2 port): uw_core's first stage (the wsize = 0 reset) named off: uw_core = uw_restW (stage 1)
   by conversion (uw_restW is HarnessFacts.uw_core's body after its first let, word for word); the commuting lemmas
   are proved on uw_restW, so cbv zeta never copies the stage-1 test (4.9 s -> under 0.9 s per sentence) *)
Definition uw_restW (s : inflate_state) (src : arr) (end_ copy : Z) : inflate_state :=
  if is_wsize s <=? copy then
    let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
    iset_whave (iset_wnext s 0) (is_wsize s)
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
      iset_whave (iset_wnext s copy) (is_wsize s)
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
      s.
Lemma uw_core_restW : forall s src e cp, HarnessFacts.uw_core s src e cp =
  uw_restW (if is_wsize s =? 0 then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0 else s) src e cp.
Proof. reflexivity. Qed.
Lemma if_totW : forall (b : bool) x y t, (if b then iset_total x t else iset_total y t) = iset_total (if b then x else y) t.
Proof. destruct b; reflexivity. Qed.
Lemma if_chkW : forall (b : bool) x y t, (if b then iset_check x t else iset_check y t) = iset_check (if b then x else y) t.
Proof. destruct b; reflexivity. Qed.
Lemma rest_totW : forall s t src e cp, uw_restW (iset_total s t) src e cp = iset_total (uw_restW s src e cp) t.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_infwWGm ()) [] "#${ep%1p%2p%3p%4p%5p'2g0000S10g001PS11g001nS12Q11Q!s4$3<S13Q12g003ZS14f4O1!s5%54S15Q!sa$5NS16!s1&nS17g006KS18g007dS19f5f4O2S1:O1S1;f1O2S1<g009?S1=g00:ZS1>g00<5S1?Q1:g00=QS1@Q11f0g00>dS1Af3g00?BS1Bf2Q1;O2S1CQ1;O6O2S1DQ1AO2Q18Q1DO1O2Q!t^'?_S1Eg00@=S1Fg00@ZS1GQ1Bf1!sI$1g00AkS1Hf1Q!s>$Q1;g00BHS1IQ!t~%JO2O1S1KO2f1Q1Kn010!s#$2!vY%L!sE%M!tO$O1Q1=Q1>Q1?!s%$:Q!u;&Q1Jf3Q1Bf2!ut%NQ1L!u0%O!sI%Q14Q1OO1Q1A!sO&Q1MO!s'$!sM$P!s5&8Q1P!uW,Q1Hg00CaS1Q!s7'FQ1I!tP$OQ1Gg00E:S1R!s:$!t+$!t}$O2S1SO1!st$S!st%>Q1S!vb&S!uY-101S1TO1S1U!sT$T!sT%=Q1T!vN$RQ1U!s{+Q1T!sa1!s4<001Q19!u%'7Q18f5O1!v9%V!va+f5!v:+f5!v91!sV$O!s/+!vA$W!u6$S1X!tx$W!u]%Y!t3'E!v9$!xi/Q!xd/!sn$Q1I!s~%O1S1ZO2S1[f1Q1Z!xb3\!sH%]!xb&S1^!xe/!u,4!s{$f3Q1NQ1\O6S1_O2S1`!xg-`!uT1]O2S1aQ1]!uO%b!s8&c!uO$b!uO%d!xp+Q!xk6`!wd'I!t'&\!xf'eO1S1f!sp$e!s8%g!sX$e!v\&hQ1e!xo3iO1S1j!sZ$i!xo+i!t1'j!t++Q1i!xo?S1k!xr1!~t%lO3i201apB0120Q13!v4$I!#3p$1Q15!uQ$!uW%<!w/-:!y47!~q,m!~q,m!|@/!xwB;f0!xB%n!~O%n!xk3o!sE%p!~O?!tb&f0!xd&o!ta%q!xa-q!xa1pO!s'$!sM$r!s5&8Q1r!~J0!xX7q!xX-!sz$o!xX's!~@&s!~@+s!v1&s!w^3tO1S1u!sT$t!xO+t!t$'u!s{+Q1t!~@J101Q!xH%11z!xH$1!xH'8!xH87f0f!tH'!xN>Bf2f0O2f0!vI%v!xS,v!xSLf0!~G0w!xW%w!xW3x!sE%y!xWF!~B1x!tj%z!x\-z!x\1yO!s'$!sM${!s5&8Q1{!x\Dz!x\-!sz$x!x\'|!x\&|!x\+|!v:&|!x\3}O1S1~!sT$}!x\+}!t$'~!s{+Q1}!#7vNlO3!xW-0Q19Q1?f4!vG,!xe$Af2!w\&!xv$!up$!s/$6S20O2S21f3O2S22!si$!y8/!#8g%f0!#4X$23Q18f0!vQ/^!wj4_O2S2!tQ,Q24!wO+!#6^'25Q1]!wH%25!wHC24!wH,!ss%!#6X&26!wH%26!wH'26!wH%26!wH227O1S28!sT$7!wH'27!t$&28!#6O+27!wHRi221i!wM$2!wM@If4O1!wQ&f!w>$9!|6,0!#;\+!sS,!{t$2:O2f0Q2:!|;22;O6S2<O2S2=!x-%>!x-;!t_$Wf4O2S2?!}u+2?O1S2@O2S2A!x=5f0!u5,0!x06B!x0,B!x0B!uS&RQ1I!sq%!x-+C!x-&C!x-+C!x-&C!ud3DO1S2E!sT$D!x-+D!x-'E!x--D!|PW!x%0Q2=!z~->O1S2F!|U/!#5$%2;!wg%GO2S2HQ2GO6S2IO2S2J!wW%K!wW6!w24f0!vh'!|h1!#4;79Q1`!x6%L!{{-L!vs+S2MO2S2N!vv&N!vv+N!vv&N!{~3OO1S2P!sT$O!vv+O!vv'P!vv-O!sa3Q!vk1!vyG>Q21!#3R%R!vB%S!zs8f0Q2@!#3l5!wd$!#CN-!ur%!zZ2T!vA%U!za,UO1S2VO2Q!u'01!u'LJQ!xT%W!u'%X!u'8!sS$Xf4O2!u3$S2Y!u6/f0Q!tP_=!x^-!zP$Z!z>+[O2S2\!th%]!th6!tV1!sw'T!v<$!t|%VO2S2^!z8;!}k%!z]'23f0!}S3_O1S2`!w0$_!y[+_!y['`!y[-_!us00!v%X\!yX$f3O2!ucB!uI=!sq&1`Q!|?%a!yH%b!|F&bO1S2cO2S2df0Q2b!tg1S2eO1S2f!sQ$e!uf+e!uf'f!uf-e!#4;b=Q2R!t7$!xY$g!un;f0!umB2d!v]'a!v]%!ug$h!uS1!~5$iO1S2j!tB$!#KA'2!#KA&2!#KA,2!#KA1S2k!uVXW!t:$KO1S2l!xF<!sR%1X!|i$!u3%m!ui+f0Q2!#LW1!tJA2Q14Q2=O1S2n!s4$!y[2!t%,!tG'>!#4$-f0!#3z3o!#3s'19Q2of4!vC%!|n%!v6J!#NH+Q2\O!#I#4!tg8!#QY$9Q1b!tB/S2p!{b8f0Q2cO2Q!xh8qO1S2r!wT$q!xh+!#L\&2r!xh-q!{=W1!uU-!wA$s!uXB!u::!#Sx1f0!#?8,t!#Hb%9Q2t!u~%u!u@%!{b%t!{b+Q2u!uu3vO1S2w!uu$v!uu+v!uu'w!uu-v!uu`8Q21O1S2x!uu6!{M'f0!tu&!v'Ef!xo'e!ug%y!ug+h!s7%zQ2y!ub3{O1S2|!tZ${!ub+{!ub'|!ub-{!sa3}!ueT!#B0-2n!#B$$!#Ag%O2S2~O1S30!v':Y!u:$31!{^5!vA+!t`W!#<@,2s!#<8%O2S32O1S33!tZ6!tP3d!tf%4!w[;f0O2Q!wA735O1S36Q18Q3!#Lj%=Q35!t[&36!wA,35!y}Z7!#Je%f0O2S37!te$6!uG/f0!#5,-f6!#Ia+6!#B,$4Q1Bf3Q18f!#Mq%!s/%6O2S38!#J`'38!vS%9f5O!#U^6!s:%1Q1Hf2!s9%!so&Q1I!t#%O1S3:O2f2Q3!#LN23!#@l$3<!#Uc%S3=!#720!u-5!s{$!u2&f2O2S3>Q3!#]2$3?!#Db+3?!u[03<O2Q3<!sM%@!s5%18Q3@!uS%A!uS/!#4663?!#By+!t%$3!yd+B!#4<$3B!s5%C!#45%3B!#G&$3D!t&%9Q3Bf5O2!y@3EO1S3F!sh$E!y@+E!y@'F!t7+Q3E!y@O9!xs+3!#g7&3=Q3A!u[63CQ3DQ3B!th3GO1S3H!th$G!th+G!th'H!th-G!thMf5O2O3f0g00EWS3I!tO$!t'$!zx$31Q31O3eQ1[!{85!z603!z6%!#aB$!z5'7!y8%7!z5'J!z-3K!s>%L!z-+M!z-37!z-,!st,f5Q1Bf4f3O2S3NQ3K!y_%!#m{,3!#m{%!sO%Q3LO2Q3!#nJ$3P!s5%18Q3P!y;%Qf6!z-BO!z--OO1Q!u0%O2S3R!z-&R!s5%S!z-'R!z-&T!t&%9Q3Rf6!z-5UO1S3V!sh$U!xD+U!xD'V!t7+Q3U!xD?!yx+Q3MQ3Q!ym7SQ3TQ3R!tO3WO1S3X!tO$W!tO+W!tO'X!tO-W!tO?f6!y_%!#4;0f2!xE%Y!xO+Z!y^5!#5p0Q1?f8!xc,8!xc%8O1f6Q1B!#vb%3[f4!x;%\!xb-\!xb%!sN%!tQ&4!#C$$S3]O2Q3!#Dg$3^Q3!#Dg%3^!w}%_f7!xpB\!xp-\O1!#D#&S3`!xo&`O1S3aO2S3b!xr'`!xr&cf7O2S3d!xu$`!s3%e!{r3fO1S3g!sq$f!wO+f!wO'g!t?'Q3f!xwHf0Q3_!xv7bQ3cQ3`!tM3hO1S3i!tM$h!tM+h!tM'i!tM,h!xu@7!xu&!#3Q$!~'J3Nf3!w`%j!x=-j!}y0!#3m%f3!x=%kO2Q3k!s[%lQ!s5$18Q3lO1O2f!s<$m!#4t+mQ3mO3e!x<-j!x<-jO1!s|%O2S3n!x<&n!s5%o!zm5!vl/!zy&>!#=k%9!uV,9!uV%9O1f7Q1Bf6f5O2S3pf5!u&%!#o7,3qO!#7-$!t@$r!yJ&sf8O2S3t!yJ$r!s3%u!w{3vO1S3w!u#$!#Ge'3!#Ge&3w!s|'Q3v!#35:!uC13sQ3r!t33xO1S3y!t3$x!t3+x!t3'y!t3,x!xz28!~q'!#Cc$QQ3cO1S3z!#Cq3Hf0!t,$!#qL'3!#qL%f0!t+%S3{O2Q3t!ti1!u<33sO1S3|!sq$s!vl%}!st$s!t{'|!su'~O2S40Q3!#s&00!w,$41!#F;4!u0$42!u05Q3|f0!u'+3~!tu3100Q!sw2!{}'3c!te'z!#4S%43O2S44!#4:$!#T=03}f0!uw5!t$+2!tY$zQ42O2S45!zt5!#6c/!zk$!#r:,:!zk%:O1f8Q1Bf7!|P$46f6!zk$47!zk,47O!#8:$1O2S4!#En$S49!sG'QQ49!sG/:f9!#;D$49f9!#;D10!#4Z-4:Q49!wS29!#3R24!wg&;!~9+4;Q4;O3e!sJ&3t!~S,tQ3tO3ei231bn0112301!zW%pB2123!wI$dQ43O2g00F1S4<Q3cf7Q43O3O!#JK$dO1S4=g00GIS4>!sE$O2O6!z'$!sB$?g00HdS4@!sB-!y614?Q4=!y7&d!vE&4?!#6M+d!v2:Q45Q44Q3c!v327O2O3e!|b-`O1S4A!|b<u!|b+uQ!|T%u!|TBrO1S4B!sc$r!x4%C!sf$r!u4'B!|T&4DO2S4E!#390!|T+F!|T23a!|L64B!|L+uQ4D!tm3!|L$F!|L9!$+'&4A!|L'GO2S4H!|L74Cf0!uo5!t$+!|L$4AQ3aO2S4I!|L>48!{P-8!{P/J!{P+8!{PBJQ48!{PDE!vc%K!{P,KQ4K!{P-u!{P,uQ3uO3e!{K<eQ4GO2Q4<Q3`f7Q4G!{F+eO1S4LQ4>!#?}%!{A&!s=$MQ4@!s=-!w~2MQ4L!x#&!#e[&4M!{<,e!{<<IQ4H!#?e0!{<,!u89!#<i8Q3oQ!#BE%n!#44%N!#H9'n!#H91000S4OO1S4PQ18Q4!#q,'4!#IO&4P!#>B&Q4!#q+1Q!#;s6Q3oQ4NQ3!$/_24QO1S4R!t4$Q!t4+Q!t4'R!t4,!#nR1!#Gg$!uyE3ZQ1!#TAH3>f2!#7f$S!#B4+4S!#T70YO2Q3Y!sM%T!s5%18Q4T!{;%U!#T7B4S!#8i,SO1!#Ig$O2S4V!#B#$4V!s5%W!ws&4V!ws&X!#T6&4V!#T61!ve$YO1S4Z!sh$Y!ve+Y!ve'Z!t6'Q4Y!ve1!x%;3ZQ4U!u@64WQ4XQ4V!tN3[O1S4\!tN$[!tN+[!tN'\!tN,[!tN?!#Se$e!#Z@13:!#4^$!$;`'4^!#3y=!#M+C3!te%BQ18!s?-!t#%_!xH%!#wd,4`!#M<6Q4_!sW%aO2Q4a!s\%bQ!s5$18Q4!$<=$4c!#M=B4!$<A,!t8$!s~%O2S4d!y#&dO1S4eO2S4f!y&'d!y&&gf7O2S4h!y,$d!s3%!#oW24jO1S4k!sq$j!w`+!#IF&4k!t@+Q4j!y1Hf0Q4c!y07fQ4gQ4d!tN3lO1S4m!tN$l!tN+l!tN'm!tN-l!y1@!#M@YQ3J!wd%n!xB-n!#MA6Q3!$Hc$4oO2Q4!$<K$4pQ!s5$18Q4pO!#MB&4q!#9]+qQ4q!#MB/4n!xA-nO1!s}&O2S4r!xA&!#>e%s!{+5!#MCU3p!{5,!s?,!u@%t!u;%u!t`-uO1Q4t!t`'!$;0$S4w!#<,$x!y`$v!s3%!#g<24zO1S4{!u8$z!x8+!$92&4{!s}+Q4z!#8`Ef0Q4wQ4!#N$1S4|O1S4}!t4$|!t4+|!t4'}!t4-!$9y1!#MV44gO1S4~!#Cr:4!#N]'4!#N]%f0!t,&S50O2Q4x!u>A4wO1S5!xB%w!vo$5!su%w!t}&5!w2'S53O2S54Q4w!u'5S55!#MX4!u2$56!#D2551!#D2&4xQ53!tv7!sw2!#Bl'g!ve'~!#4o&57O2S58!#D3652f0!t%10!t%/!#D3$~Q56O2S59!{25!#MYL46!{%,!s?,!tn%:!{%$5;!{%,5;O1Q5:!{%&5!#kC$S5!$,T'QQ5=!sH0>!#EA&5=!#EA3!#5-/5>Q5=!wf2!#EA354!wz%?!~b+5?Q5?!#EA+4x!~|,xQ4x!#EA=4hQ57!#EA$4gf7Q57!#EA&4hO1S5@Q4>!s@$!#EA&!s=%AQ4@!s=-!y52AQ5@!y6&!#\~&5A!#6e,h!{;;59Q58Q4g!#6w6!#MX,4dO1S5B!|d<y!|d+yQ!|U%y!|UBvO1S5C!sc$v!wy%D!sf$!#Z8&5C!|U+EO2S5F!#3=3!wY%G!|U24e!|M7C!|M+yQ5E!tn7!so2!|M+!#QF&5B!|M+HO2S5I!|M8Df0!t%10!t%/!|M$5BQ4eO2S5J!|M>5<!{@-<!{@0K!{@+<!{@BKQ5<!{@DF!ve%L!{@,LQ5L!{@-y!{@,yQ4y!{@?iQ5H!{@&df7Q5H!{@+iO1S5M!{@$d!{@-!s=$N!{@$d!{@:NQ5M!x%&!$1c&5N!{@-i!{@<JQ5I!#@&3!#M\V4sQ!#Bc%!#bW%5O!#M\&4r!#no55PO1S5QQ18Q5!$_I%=Q5P!u4'Q!#>\'Q5P!|4A!tN+5OQ4r!t53RO1S5S!t5$R!t5+R!t5'S!t5-!#o81!#M^J4!$3,1!#M^>Q3!#7\%T!#BR+5T!#M_/4]O2Q4!#mv$5U!s5%18Q5U!{?%V!#M_B5T!#8_,TO1!#JC%O2S5W!#BD$5!$`:$5X!ww&5!$`X%5Y!#M`&5W!#zp55ZO1S5[!sh$Z!vh+Z!vh'[!t7+Q5Z!sa1!x,;4^Q5V!uB65XQ5YQ5!#s,1S5\O1S5]!tO$\!tO+!#p]&5]!tO-\!tO?!#Mb%!{DE^Q!$+Q8g!$+J75^O1S5_!tm$^!tm+^!tm'_!$+J+5^!v>Dkf4!ts>8Q19Q32!#UY$Q4>!s2'6!sA&2~!sA,!s2&6Q2g!s5$1!s5'Zg00J?S5`Q!$PR$O6Q1IQ2]O1Q5`Q!$E&$O6Q2Fg00KZS5a!sN-=Q2XQ2l!#4u$2Wf3Q2l!#4u$=Q2SQ2g!s@&Rf3Q2g!s@%>Q2!#Q^$g00M6S5b!t2$Q1A!sE+>Q2[O2Q5b!t8$Q2[!s@+KQ2G!s@&Jf3Q2G!s@+2!sy$!s@$1!st-?!st$I!t;$NNS5c!sy&I!sE'19!#~5%5dQ2<O2Q5cf4f3Q2<!sH'5dQ20!s?-0!#7N&5dO1S5eQ4>!si%!vW%!s<%fQ5`!s<,4!s<&gQ5a!s<,!yy/7Q5e!#<d&!#3F$5d!~y&5g!$Q,,5eO2Q5e!~t%h!uj%18Q5!#v`%!ss%!#Ur,!t/%!$V\/5eQ5f!#=2$iO2f0Q5!#8d-000S5j!sE%k!#VM%!#5'-!tf05ff2Q29Q5j!t_%l!#4|,lO!$\d-5kO2Q5!#v]$5m!s5%18Q5!$gI/!#4u7l!#4u,lO1Q!tk%O2S5!#vX%5n!sj%>Q5!#`F$Q5n!}I3oO1S5p!sT$o!}I+o!}I'p!s{+Q5o!}I?!#4o:37!{W$RQ2x!wL22G!vb12~!{$%30!um>32O1Q33!uK%3!{@&3!#7-3qO1S5r!uK$!$C0'5!#xU&5r!$:o'Q5!$C0M!z[$3e!z\%g00OgS5sQ5df2f1f0O4Q19Q5sf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271t!s1$7i281s!s1$8o").
Qed.
Lemma rest_chkW : forall s t src e cp, uw_restW (iset_check s t) src e cp = iset_check (uw_restW s src e cp) t.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_infwWGm ()) [] "#${ep%1p%2p%3p%4p%5p'2g0000S10g001PS11g001nS12Q11Q!s4$3<S13Q12g003ZS14f4O1!s5%54S15Q!sa$5NS16!s1&nS17g006KS18g00Q=S19f5f4O2S1:O1S1;f1O2S1<g009?S1=g00:ZS1>g00<5S1?Q1:g00=QS1@Q11f0g00>dS1Af3g00?BS1Bf2Q1;O2S1CQ1;O6O2S1DQ1AO2Q18Q1DO1O2Q!t^'?_S1Eg00@=S1Fg00@ZS1GQ1Bf1!sI$1g00AkS1Hf1Q!s>$Q1;g00BHS1IQ!t~%JO2O1S1KO2f1Q1Kn010!s#$2!vY%L!sE%M!tO$O1Q1=Q1>Q1?!s%$:Q!u;&Q1Jf3Q1Bf2!ut%NQ1L!u0%O!sI%Q14Q1OO1Q1A!sO&Q1MO!s'$!sM$P!s5&8Q1P!uW,Q1Hg00CaS1Q!s7'FQ1I!tP$OQ1Gg00E:S1R!s:$!t+$!t}$O2S1SO1!st$S!st%>Q1S!vb&S!uY-101S1TO1S1U!sT$T!sT%=Q1T!vN$RQ1U!s{+Q1T!sa1!s4<001Q19!u%'7Q18f5O1!v9%V!va+f5!v:+f5!v91!sV$O!s/+!vA$W!u6$S1X!tx$W!u]%Y!t3'E!v9$!xi/Q!xd/!sn$Q1I!s~%O1S1ZO2S1[f1Q1Z!xb3\!sH%]!xb&S1^!xe/!u,4!s{$f3Q1NQ1\O6S1_O2S1`!xg-`!uT1]O2S1aQ1]!uO%b!s8&c!uO$b!uO%d!xp+Q!xk6`!wd'I!t'&\!xf'eO1S1f!sp$e!s8%g!sX$e!v\&hQ1e!xo3iO1S1j!sZ$i!xo+i!t1'j!t++Q1i!xo?S1k!xr1!~t%lO3i201apB0120Q13!v4$I!#3p$1Q15!uQ$!uW%<!w/-:!y47!~q,m!~q,m!|@/!xwB;f0!xB%n!~O%n!xk3o!sE%p!~O?!tb&f0!xd&o!ta%q!xa-q!xa1pO!s'$!sM$r!s5&8Q1r!~J0!xX7q!xX-!sz$o!xX's!~@&s!~@+s!v1&s!w^3tO1S1u!sT$t!xO+t!t$'u!s{+Q1t!~@J101Q!xH%11z!xH$1!xH'8!xH87f0f!tH'!xN>Bf2f0O2f0!vI%v!xS,v!xSLf0!~G0w!xW%w!xW3x!sE%y!xWF!~B1x!tj%z!x\-z!x\1yO!s'$!sM${!s5&8Q1{!x\Dz!x\-!sz$x!x\'|!x\&|!x\+|!v:&|!x\3}O1S1~!sT$}!x\+}!t$'~!s{+Q1}!#7vNlO3!xW-0Q19Q1?f4!vG,!xe$Af2!w\&!xv$!up$!s/$6S20O2S21f3O2S22!si$!y8/!#8g%f0!#4X$23Q18f0!vQ/^!wj4_O2S2!tQ,Q24!wO+!#6^'25Q1]!wH%25!wHC24!wH,!ss%!#6X&26!wH%26!wH'26!wH%26!wH227O1S28!sT$7!wH'27!t$&28!#6O+27!wHRi221i!wM$2!wM@If4O1!wQ&f!w>$9!|6,0!#;\+!sS,!{t$2:O2f0Q2:!|;22;O6S2<O2S2=!x-%>!x-;!t_$Wf4O2S2?!}u+2?O1S2@O2S2A!x=5f0!u5,0!x06B!x0,B!x0B!uS&RQ1I!sq%!x-+C!x-&C!x-+C!x-&C!ud3DO1S2E!sT$D!x-+D!x-'E!x--D!|PW!x%0Q2=!z~->O1S2F!|U/!#5$%2;!wg%GO2S2HQ2GO6S2IO2S2J!wW%K!wW6!w24f0!vh'!|h1!#4;79Q1`!x6%L!{{-L!vs+S2MO2S2N!vv&N!vv+N!vv&N!{~3OO1S2P!sT$O!vv+O!vv'P!vv-O!sa3Q!vk1!vyG>Q21!#3R%R!vB%S!zs8f0Q2@!#3l5!wd$!#CN-!ur%!zZ2T!vA%U!za,UO1S2VO2Q!u'01!u'LJQ!xT%W!u'%X!u'8!sS$Xf4O2!u3$S2Y!u6/f0Q!tP_=!x^-!zP$Z!z>+[O2S2\!th%]!th6!tV1!sw'T!v<$!t|%VO2S2^!z8;!}k%!z]'23f0!}S3_O1S2`!w0$_!y[+_!y['`!y[-_!us00!v%X\!yX$f3O2!ucB!uI=!sq&1`Q!|?%a!yH%b!|F&bO1S2cO2S2df0Q2b!tg1S2eO1S2f!sQ$e!uf+e!uf'f!uf-e!#4;b=Q2R!t7$!xY$g!un;f0!umB2d!v]'a!v]%!ug$h!uS1!~5$iO1S2j!tB$!#KA'2!#KA&2!#KA,2!#KA1S2k!uVXW!t:$KO1S2l!xF<!sR%1X!|i$!u3%m!ui+f0Q2!#LW1!tJA2Q14Q2=O1S2n!s4$!y[2!t%,!tG'>!#4$-f0!#3z3o!#3s'19Q2of4!vC%!|n%!v6J!#NH+Q2\O!#I#4!tg8!#QY$9Q1b!tB/S2p!{b8f0Q2cO2Q!xh8qO1S2r!wT$q!xh+!#L\&2r!xh-q!{=W1!uU-!wA$s!uXB!u::!#Sx1f0!#?8,t!#Hb%9Q2t!u~%u!u@%!{b%t!{b+Q2u!uu3vO1S2w!uu$v!uu+v!uu'w!uu-v!uu`8Q21O1S2x!uu6!{M'f0!tu&!v'Ef!xo'e!ug%y!ug+h!s7%zQ2y!ub3{O1S2|!tZ${!ub+{!ub'|!ub-{!sa3}!ueT!#B0-2n!#B$$!#Ag%O2S2~O1S30!v':Y!u:$31!{^5!vA+!t`W!#<@,2s!#<8%O2S32O1S33!tZ6!tP3d!tf%4!w[;f0O2Q!wA735O1S36Q18Q3!#Lj%=Q35!t[&36!wA,35!y}Z7!#Je%f0O2S37!te$6!uG/f0!#5,-f6!#Ia+6!#B,$4Q1Bf3Q18f!#Mq%!s/%6O2S38!#J`'38!vS%9f5O!#U^6!s:%1Q1Hf2!s9%!so&Q1I!t#%O1S3:O2f2Q3!#LN23!#@l$3<!#Uc%S3=!#720!u-5!s{$!u2&f2O2S3>Q3!#]2$3?!#Db+3?!u[03<O2Q3<!sM%@!s5%18Q3@!uS%A!uS/!#4663?!#By+!t%$3!yd+B!#4<$3B!s5%C!#45%3B!#G&$3D!t&%9Q3Bf5O2!y@3EO1S3F!sh$E!y@+E!y@'F!t7+Q3E!y@O9!xs+3!#g7&3=Q3A!u[63CQ3DQ3B!th3GO1S3H!th$G!th+G!th'H!th-G!thMf5O2O3f0g00EWS3I!tO$!t'$!zx$31Q31O3eQ1[!{85!z603!z6%!#aB$!z5'7!y8%7!z5'J!z-3K!s>%L!z-+M!z-37!z-,!st,f5Q1Bf4f3O2S3NQ3K!y_%!#m{,3!#m{%!sO%Q3LO2Q3!#nJ$3P!s5%18Q3P!y;%Qf6!z-BO!z--OO1Q!u0%O2S3R!z-&R!s5%S!z-'R!z-&T!t&%9Q3Rf6!z-5UO1S3V!sh$U!xD+U!xD'V!t7+Q3U!xD?!yx+Q3MQ3Q!ym7SQ3TQ3R!tO3WO1S3X!tO$W!tO+W!tO'X!tO-W!tO?f6!y_%!#4;0f2!xE%Y!xO+Z!y^5!#5p0Q1?f8!xc,8!xc%8O1f6Q1B!#vb%3[f4!x;%\!xb-\!xb%!sN%!tQ&4!#C$$S3]O2Q3!#Dg$3^Q3!#Dg%3^!w}%_f7!xpB\!xp-\O1!#D#&S3`!xo&`O1S3aO2S3b!xr'`!xr&cf7O2S3d!xu$`!s3%e!{r3fO1S3g!sq$f!wO+f!wO'g!t?'Q3f!xwHf0Q3_!xv7bQ3cQ3`!tM3hO1S3i!tM$h!tM+h!tM'i!tM,h!xu@7!xu&!#3Q$!~'J3Nf3!w`%j!x=-j!}y0!#3m%f3!x=%kO2Q3k!s[%lQ!s5$18Q3lO1O2f!s<$m!#4t+mQ3mO3e!x<-j!x<-jO1!s|%O2S3n!x<&n!s5%o!zm5!vl/!zy&>!#=k%9!uV,9!uV%9O1f7Q1Bf6f5O2S3pf5!u&%!#o7,3qO!#7-$!t@$r!yJ&sf8O2S3t!yJ$r!s3%u!w{3vO1S3w!u#$!#Ge'3!#Ge&3w!s|'Q3v!#35:!uC13sQ3r!t33xO1S3y!t3$x!t3+x!t3'y!t3,x!xz28!~q'!#Cc$QQ3cO1S3z!#Cq3Hf0!t,$!#qL'3!#qL%f0!t+%S3{O2Q3t!ti1!u<33sO1S3|!sq$s!vl%}!st$s!t{'|!su'~O2S40Q3!#s&00!w,$41!#F;4!u0$42!u05Q3|f0!u'+3~!tu3100Q!sw2!{}'3c!te'z!#4S%43O2S44!#4:$!#T=03}f0!uw5!t$+2!tY$zQ42O2S45!zt5!#6c/!zk$!#r:,:!zk%:O1f8Q1Bf7!|P$46f6!zk$47!zk,47O!#8:$1O2S4!#En$S49!sG'QQ49!sG/:f9!#;D$49f9!#;D10!#4Z-4:Q49!wS29!#3R24!wg&;!~9+4;Q4;O3e!sJ&3t!~S,tQ3tO3ei231bn0112301!zW%pB2123!wI$dQ43O2g00RXS4<Q3cf7Q43O3O!#JK$dO1S4=g00T0S4>!sE$O2O6!z'$!sB$?g00UKS4@!sB-!y614?Q4=!y7&d!vE&4?!#6M+d!v2:Q45Q44Q3c!v327O2O3e!|b-`O1S4A!|b<u!|b+uQ!|T%u!|TBrO1S4B!sc$r!x4%C!sf$r!u4'B!|T&4DO2S4E!#390!|T+F!|T23a!|L64B!|L+uQ4D!tm3!|L$F!|L9!$+'&4A!|L'GO2S4H!|L74Cf0!uo5!t$+!|L$4AQ3aO2S4I!|L>48!{P-8!{P/J!{P+8!{PBJQ48!{PDE!vc%K!{P,KQ4K!{P-u!{P,uQ3uO3e!{K<eQ4GO2Q4<Q3`f7Q4G!{F+eO1S4LQ4>!#?}%!{A&!s=$MQ4@!s=-!w~2MQ4L!x#&!#e[&4M!{<,e!{<<IQ4H!#?e0!{<,!u89!#<i8Q3oQ!#BE%n!#44%N!#H9'n!#H91000S4OO1S4PQ18Q4!#q,'4!#IO&4P!#>B&Q4!#q+1Q!#;s6Q3oQ4NQ3!$/_24QO1S4R!t4$Q!t4+Q!t4'R!t4,!#nR1!#Gg$!uyE3ZQ1!#TAH3>f2!#7f$S!#B4+4S!#T70YO2Q3Y!sM%T!s5%18Q4T!{;%U!#T7B4S!#8i,SO1!#Ig$O2S4V!#B#$4V!s5%W!ws&4V!ws&X!#T6&4V!#T61!ve$YO1S4Z!sh$Y!ve+Y!ve'Z!t6'Q4Y!ve1!x%;3ZQ4U!u@64WQ4XQ4V!tN3[O1S4\!tN$[!tN+[!tN'\!tN,[!tN?!#Se$e!#Z@13:!#4^$!$;`'4^!#3y=!#M+C3!te%BQ18!s?-!t#%_!xH%!#wd,4`!#M<6Q4_!sW%aO2Q4a!s\%bQ!s5$18Q4!$<=$4c!#M=B4!$<A,!t8$!s~%O2S4d!y#&dO1S4eO2S4f!y&'d!y&&gf7O2S4h!y,$d!s3%!#oW24jO1S4k!sq$j!w`+!#IF&4k!t@+Q4j!y1Hf0Q4c!y07fQ4gQ4d!tN3lO1S4m!tN$l!tN+l!tN'm!tN-l!y1@!#M@YQ3J!wd%n!xB-n!#MA6Q3!$Hc$4oO2Q4!$<K$4pQ!s5$18Q4pO!#MB&4q!#9]+qQ4q!#MB/4n!xA-nO1!s}&O2S4r!xA&!#>e%s!{+5!#MCU3p!{5,!s?,!u@%t!u;%u!t`-uO1Q4t!t`'!$;0$S4w!#<,$x!y`$v!s3%!#g<24zO1S4{!u8$z!x8+!$92&4{!s}+Q4z!#8`Ef0Q4wQ4!#N$1S4|O1S4}!t4$|!t4+|!t4'}!t4-!$9y1!#MV44gO1S4~!#Cr:4!#N]'4!#N]%f0!t,&S50O2Q4x!u>A4wO1S5!xB%w!vo$5!su%w!t}&5!w2'S53O2S54Q4w!u'5S55!#MX4!u2$56!#D2551!#D2&4xQ53!tv7!sw2!#Bl'g!ve'~!#4o&57O2S58!#D3652f0!t%10!t%/!#D3$~Q56O2S59!{25!#MYL46!{%,!s?,!tn%:!{%$5;!{%,5;O1Q5:!{%&5!#kC$S5!$,T'QQ5=!sH0>!#EA&5=!#EA3!#5-/5>Q5=!wf2!#EA354!wz%?!~b+5?Q5?!#EA+4x!~|,xQ4x!#EA=4hQ57!#EA$4gf7Q57!#EA&4hO1S5@Q4>!s@$!#EA&!s=%AQ4@!s=-!y52AQ5@!y6&!#\~&5A!#6e,h!{;;59Q58Q4g!#6w6!#MX,4dO1S5B!|d<y!|d+yQ!|U%y!|UBvO1S5C!sc$v!wy%D!sf$!#Z8&5C!|U+EO2S5F!#3=3!wY%G!|U24e!|M7C!|M+yQ5E!tn7!so2!|M+!#QF&5B!|M+HO2S5I!|M8Df0!t%10!t%/!|M$5BQ4eO2S5J!|M>5<!{@-<!{@0K!{@+<!{@BKQ5<!{@DF!ve%L!{@,LQ5L!{@-y!{@,yQ4y!{@?iQ5H!{@&df7Q5H!{@+iO1S5M!{@$d!{@-!s=$N!{@$d!{@:NQ5M!x%&!$1c&5N!{@-i!{@<JQ5I!#@&3!#M\V4sQ!#Bc%!#bW%5O!#M\&4r!#no55PO1S5QQ18Q5!$_I%=Q5P!u4'Q!#>\'Q5P!|4A!tN+5OQ4r!t53RO1S5S!t5$R!t5+R!t5'S!t5-!#o81!#M^J4!$3,1!#M^>Q3!#7\%T!#BR+5T!#M_/4]O2Q4!#mv$5U!s5%18Q5U!{?%V!#M_B5T!#8_,TO1!#JC%O2S5W!#BD$5!$`:$5X!ww&5!$`X%5Y!#M`&5W!#zp55ZO1S5[!sh$Z!vh+Z!vh'[!t7+Q5Z!sa1!x,;4^Q5V!uB65XQ5YQ5!#s,1S5\O1S5]!tO$\!tO+!#p]&5]!tO-\!tO?!#Mb%!{DE^Q!$+Q8g!$+J75^O1S5_!tm$^!tm+^!tm'_!$+J+5^!v>Dkf4!ts>8Q19Q32!#UY$Q4>!s2'6!sA&2~!sA,!s2&6Q2g!s5$1!s5'Zg00VfS5`Q!$PR$O6Q1IQ2]O1Q5`Q!$E&$O6Q2Fg00XAS5a!sN-=Q2XQ2l!#4u$2Wf3Q2l!#4u$=Q2SQ2g!s@&Rf3Q2g!s@%>Q2!#Q^$g00Y]S5b!t2$Q1A!sE+>Q2[O2Q5b!t8$Q2[!s@+KQ2G!s@&Jf3Q2G!s@+2!sy$!s@$1!st-?!st$I!t;$[5S5c!sy&I!sE'19!#~5%5dQ2<O2Q5cf4f3Q2<!sH'5dQ20!s?-0!#7N&5dO1S5eQ4>!si%!vW%!s<%fQ5`!s<,4!s<&gQ5a!s<,!yy/7Q5e!#<d&!#3F$5d!~y&5g!$Q,,5eO2Q5e!~t%h!uj%18Q5!#v`%!ss%!#Ur,!t/%!$V\/5eQ5f!#=2$iO2f0Q5!#8d-000S5j!sE%k!#VM%!#5'-!tf05ff2Q29Q5j!t_%l!#4|,lO!$\d-5kO2Q5!#v]$5m!s5%18Q5!$gI/!#4u7l!#4u,lO1Q!tk%O2S5!#vX%5n!sj%>Q5!#`F$Q5n!}I3oO1S5p!sT$o!}I+o!}I'p!s{+Q5o!}I?!#4o:37!{W$RQ2x!wL22G!vb12~!{$%30!um>32O1Q33!uK%3!{@&3!#7-3qO1S5r!uK$!$C0'5!#xU&5r!$:o'Q5!$C0M!z[$3e!z\%g00OgS5sQ5df2f1f0O4Q19Q5sf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271t!s1$7i281s!s1$8o").
Qed.

Lemma uw_core_totW : forall s t src e cp,
  HarnessFacts.uw_core (iset_total s t) src e cp = iset_total (HarnessFacts.uw_core s src e cp) t.
Proof.
  intros s t src e cp. rewrite !uw_core_restW.
  rewrite tot_is_wsizeW, tot_is_wbitsW, tot_wsizeW, tot_wnextW, tot_whaveW, if_totW.
  apply rest_totW.
Qed.

Lemma uw_core_chkW : forall s t src e cp,
  HarnessFacts.uw_core (iset_check s t) src e cp = iset_check (HarnessFacts.uw_core s src e cp) t.
Proof.
  intros s t src e cp. rewrite !uw_core_restW.
  rewrite chk_is_wsizeW, chk_is_wbitsW, chk_wsizeW, chk_wnextW, chk_whaveW, if_chkW.
  apply rest_chkW.
Qed.

Section Uw.
  Variables (b : Prog.blk) (g : Z -> Z) (src : arr) (e copy : Z).
  Local Abbreviation U s := (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e copy).

  Lemma uw_fieldsW : forall s,
    is_wrap (U s) = is_wrap s /\ is_total (U s) = is_total s /\ is_flags (U s) = is_flags s
    /\ is_check (U s) = is_check s /\ is_bits (U s) = is_bits s /\ is_last (U s) = is_last s
    /\ is_mode (U s) = is_mode s.
  Proof.
    intros s. destruct (HB.uw_core_fields (HarnessFacts.uw_fresh s b g) src e copy) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
    rewrite F1, F2, F3, F4, F5, F6, F7. repeat split; reflexivity.
  Qed.

  Lemma uw_iset_totalW : forall s t, U (iset_total s t) = iset_total (U s) t.
  Proof.
    intros s t. change (HarnessFacts.uw_fresh (iset_total s t) b g) with (iset_total (HarnessFacts.uw_fresh s b g) t).
    apply uw_core_totW.
  Qed.

  Lemma uw_iset_checkW : forall s k, U (iset_check s k) = iset_check (U s) k.
  Proof.
    intros s k. change (HarnessFacts.uw_fresh (iset_check s k) b g) with (iset_check (HarnessFacts.uw_fresh s b g) k).
    apply uw_core_chkW.
  Qed.

  Lemma uw_sL_commW : forall (v : InflCtx6.icv) s c r,
    Infl6C.sL (U s) c r = U (Infl6C.sL s c r) /\ Infl6C.cL v (U s) c r = Infl6C.cL v s c r.
  Proof.
    intros v s c r. destruct (uw_fieldsW s) as (Fw & Ft & Ff & Fk & _).
    assert (EN : Infl6B.noupd (U s) r = Infl6B.noupd s r) by (unfold Infl6B.noupd; rewrite Fw; reflexivity).
    assert (EK : Infl6C.ckA (U s) c r = Infl6C.ckA s c r)
      by (unfold Infl6C.ckA, InflateArms.UPDATE_CHECK_bytes; rewrite Ff, Fk; reflexivity).
    assert (ES : Infl6C.sL (U s) c r = U (Infl6C.sL s c r)).
    { unfold Infl6C.sL, Infl6B.sT. rewrite EN, EK, Ft.
      destruct (Infl6B.noupd s r); [rewrite uw_iset_totalW; reflexivity|].
      rewrite uw_iset_checkW, uw_iset_totalW. reflexivity. }
    split; [exact ES|].
    unfold Infl6C.cL. rewrite EN, EK, ES. f_equal.
    destruct (uw_fieldsW (Infl6C.sL s c r)) as (_ & _ & _ & _ & Fb & Fl & Fm).
    unfold Infl6B.dtv. rewrite Fb, Fl, Fm. reflexivity.
  Qed.
End Uw.

(** ** the granted result against the machine's updated leave state (any garbage g on the machine side) *)
Lemma w_grant_modelA : forall (v : InflCtx6.icv) ist sT zc flush s0 c0 r0 wh wp hd1 t garb g so1,
  InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateIeq.SEQ ist sT ->
  Inflate.inflateStateCheck ist = false -> is_head ist = 0 -> HB.RG wp ->
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true ->
  is_window_blk (w_s (RESTORE wp)) = None ->
  ir_in r0 = InflCtx6.cv_NI v - 4 -> 0 <= ir_out r0 - ir_left r0 < 2 ^ 32 ->
  (forall b g', fst (HarnessFacts.inflate_p ivar_16 (Some (b, g')) sT zc flush)
     = HarnessFacts.leave_tail flush
         (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR s0 r0) b g') (ic_outbuf (Infl6B.cR c0 r0))
            (ic_next_out (Infl6B.cR c0 r0)) (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))))
         (Infl6B.cR c0 r0) r0) ->
  let X := A_infwWm.kfWA flush wh hd1 t garb (Some so1) in
  InflateIeq.SEQ (fst (fst X))
    (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6C.sL (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) (Z.to_N t) g)
       (ic_outbuf (Infl6B.cR c0 r0)) (ir_put r0) (ir_out r0 - ir_left r0))
  /\ snd (fst X) = zret_of_icall (Infl6C.cL v (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) (Infl6B.retv v flush r0)
  /\ snd X = hd1.
Proof.
  intros v ist sT zc flush s0 c0 r0 wh wp hd1 t garb g so1 CARi ZC N4 SQ Hc H0 G ELp SRL NN WN HI HO EGT. cbv zeta.
  set (a1 := Some (Z.to_N t, garb t)).
  unfold A_infwWm.kfWA. cbv beta iota. fold a1.
  (* the hooked leave asks and is granted: lv_so is Some *)
  assert (NN' : HB.lv_so flush wp a1 <> None).
  { unfold HB.lv_so. destruct (HB.lv_need flush wp); [| discriminate].
    destruct (is_window_blk (fst (HB.lv_pre wp))); discriminate. }
  (* the model's grant is inflate_p's at a1 (leave_same), up to a dead length *)
  assert (ERM : fst (HarnessFacts.inflate_p ivar_16 a1 ist zc flush) = HB.lv_fin flush wp (HB.lv_so flush wp a1)).
  { rewrite (HB.inflate_p_went ivar_16 _ ist zc flush Hc), ELp. cbv beta iota. symmetry.
    exact (HB.leave_same flush wp a1 G NN'). }
  assert (H0wp : is_head (w_s wp) = 0)
    by exact (ZiInflDU.loop_head0 ivar_16 flush (HB.went ist zc) wp ltac:(rewrite ZiInflDU.went_head; exact H0)
                ltac:(rewrite ELp; reflexivity)).
  assert (BR : HB.brel (HB.lv_fin flush wh (HB.lv_so flush wh a1)) (HB.lv_fin flush wp (HB.lv_so flush wp a1))).
  { destruct SRL as [-> | (l & -> & DW & Ll)]; [apply HB.brel_refl|].
    rewrite HB.lv_so_len. destruct (HB.lv_so flush wp a1) as [s'|] eqn:ES; [| exfalso; exact (NN' eq_refl)].
    cbn [option_map]. rewrite HB.lv_fin_len_some. cbn [HB.lv_fin snd].
    apply HB.brel_len. right. split; [| exact Ll].
    apply HB.dead_live. rewrite (HB.lv_so_mode flush wp a1 s' ES). exact (proj1 DW). }
  assert (HT : InflateIeq.hlen_live (is_mode (fst (HB.lv_fin flush wp (HB.lv_so flush wp a1)))) = true ->
               is_length (fst (HB.lv_fin flush wh (HB.lv_so flush wh a1)))
               = is_length (fst (HB.lv_fin flush wp (HB.lv_so flush wp a1)))).
  { intros HH. destruct SRL as [-> | (l & -> & DW & Ll)]; [reflexivity|]. exfalso.
    destruct (HB.lv_so flush wp a1) as [s'|] eqn:ES; [| exact (NN' eq_refl)].
    cbn [HB.lv_fin fst] in HH. rewrite (HB.lv_so_mode flush wp a1 s' ES) in HH.
    destruct DW as (_ & DH). rewrite (DH H0wp) in HH. discriminate HH. }
  (* the twin's grant at the machine's garbage: leave_tail after the window, the tail commuted through *)
  pose proof (EGT (Z.to_N t) g) as EG.
  destruct (Infl6B.cR_fields c0 r0) as (Q01 & Q02 & Q03 & Q04 & _).
  rewrite (Infl6C.leave_tail_eq v flush _ (Infl6B.cR c0 r0) r0 Q01 Q04 Q03 HI HO) in EG.
  destruct (uw_sL_commW (Z.to_N t) g (ic_outbuf (Infl6B.cR c0 r0)) (ic_next_out (Infl6B.cR c0 r0))
              (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))) v (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0)
    as (C1 & C2).
  rewrite C1, C2 in EG. rewrite Q03, Q04, (ZIface.wrap32_id (ir_out r0 - ir_left r0) HO) in EG.
  (* the two grants carry the same block (SEQ_INFL16G) *)
  destruct (InflateIeq16.SEQ_INFL16G a1 (Some (Z.to_N t, g)) ist sT zc flush eq_refl CARi ZC N4 SQ)
    as (_ & (ZEQ & SQR) & EDT).
  (* (C) the conversion cure (                 ; the statement is untouched): the laid line was `rewrite ERM, EG in
     ZEQ, SQR, EDT. cbn [fst snd] in ZEQ, SQR, EDT.`: the cbn leaves no trace in the term, so at Qed the kernel met
     `fst (uw_core .., zret ..)` against `uw_core ..` where SQR is used, and on that tie it unfolds the RIGHT head,
     uw_core, over the whole state (Qed 23 s). Here the two components of EG are made by terms (f_equal, then the
     local projection equations FP / SP on variables) and rewritten in: nothing is left to convert *)
  assert (FP : forall (p : inflate_state) (q : ZRet), fst (p, q) = p) by reflexivity.
  assert (SP : forall (p : inflate_state) (q : ZRet), snd (p, q) = q) by reflexivity.
  pose proof (eq_trans (f_equal fst EG) (FP _ _)) as EGs.
  pose proof (eq_trans (f_equal snd EG) (SP _ _)) as EGz.
  rewrite EGs in SQR. rewrite EGz in ZEQ, EDT. rewrite ERM in ZEQ, SQR, EDT.
  pose proof (ZiInflHmU.brel_SEQ _ _ _ BR HT SQR) as SQJ.
  split; [exact SQJ|]. split; [| reflexivity].
  destruct BR as (_ & _ & _ & BRz). rewrite BRz.
  symmetry. exact (ZiInflHmU.zret_eq _ _ ZEQ EDT).
Qed.

(** the granted result's own facts: its carrier (car_inflate on the run at a hooks' state that grants block t, schedule
    0) and its result ranges (infl_res_facts_car at the same answer, leave_same) *)
Lemma w_grant_factsA : forall (req garb : Z -> Z -> Z) ist zc flush hd wh wp hd1 (rq t : Z) so1,
  InflateCarDef.CAR ist -> is_head ist = 0 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  Inflate.inflateStateCheck ist = false -> HB.RG wp ->
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  (forall g, InflateHead.inflate_hm ivar_16 (hooksD req garb) ist zc flush hd g
             = Prog.MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (A_infwWm.HW.hk_ans garb g)), hd1),
                          A_infwWm.HW.hk_after req rq 1 g)) ->
  let X := A_infwWm.kfWA flush wh hd1 t garb (Some so1) in
  InflateCarDef.CAR (fst (fst X))
  /\ InflateResFacts.res_facts (zlength (zc_input zc)) (zc_avail_out zc) (snd (fst X)).
Proof.
  intros req garb ist zc flush hd wh wp hd1 rq t so1 CARi H0 ZC N4 Hc G ELp SRL EALL. cbv zeta.
  unfold A_infwWm.kfWA. cbv beta iota.
  set (a := Some (Z.to_N t, garb t)).
  split.
  - (* the carrier: the run at a hooks' state that grants block t *)
    set (gg := mkG t 0 [] []).
    assert (HA : A_infwWm.HW.hk_ans garb gg = a).
    { unfold A_infwWm.HW.hk_ans, gg. cbn [zg_sched32 zg_cfg zg_tick].
      assert (AB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.aef_bit 0
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.sched_ext []) t = false).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.aef_bit.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.sched_ext
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslBytes.lengthN].
        destruct (t <? 32); [apply Z.testbit_0_l|]. cbv zeta.
        replace ((Z.to_N ((t - 32) / 8) <? 0)%N) with false; [reflexivity|]. symmetry. apply N.ltb_ge. lia. }
      rewrite AB. reflexivity. }
    pose proof (EALL gg) as E. rewrite HA in E.
    exact (InflateCarInflate.car_inflate ivar_16 (hooksD req garb) ist zc flush hd gg _ _ eq_refl ZC N4 E CARi).
  - (* the ranges: inflate_p at the same answer has the same z_stream and output *)
    assert (NN' : HB.lv_so flush wp a <> None).
    { unfold HB.lv_so. destruct (HB.lv_need flush wp); [| discriminate].
      destruct (is_window_blk (fst (HB.lv_pre wp))); discriminate. }
    assert (ERM : snd (fst (HarnessFacts.inflate_p ivar_16 a ist zc flush)) = snd (HB.lv_fin flush wp (HB.lv_so flush wp a))).
    { rewrite (HB.inflate_p_went ivar_16 _ ist zc flush Hc), ELp. cbv beta iota.
      rewrite <- (HB.leave_same flush wp a G NN'). reflexivity. }
    pose proof (InflateResFacts.infl_res_facts_car a ist zc flush CARi H0 ZC N4) as RF. rewrite ERM in RF.
    assert (ESN : snd (HB.lv_fin flush wh (HB.lv_so flush wh a)) = snd (HB.lv_fin flush wp (HB.lv_so flush wp a))).
    { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|].
      rewrite HB.lv_so_len. destruct (HB.lv_so flush wp a) as [s'|] eqn:ES; [| exfalso; exact (NN' eq_refl)].
      cbn [option_map]. rewrite HB.lv_fin_len_some. reflexivity. }
    rewrite ESN. exact RF.
Qed.

(** zlib 1.4 (                 ): the requested pair (ZiSeqR.rqp) of the two granted states, for srep_infA's twin
    relation ZiSeqR.SEQr. NEW lemmas beside w_grant_modelA / w_grant_factsA, whose statements stand as they were
    (DUA/Zc/ZcInfWJFA cites them).
    - the machine's side: the socket's twin is the twin's granted inflate_p result (w_grant_modelA's EG step), and
      inflate_p keeps the pair (ZiKeepRq.inflate_p_rqp);
    - the model's side: the hooked run at a hooks' state that grants block t (w_grant_factsA's gg), and the hooked
      inflate keeps the pair (      's ZtKeepQ.ihm_rq). *)
Lemma w_grant_rqpA : forall (v : InflCtx6.icv) sT zc flush s0 c0 r0 t g,
  ir_in r0 = InflCtx6.cv_NI v - 4 -> 0 <= ir_out r0 - ir_left r0 < 2 ^ 32 ->
  (forall b g', fst (HarnessFacts.inflate_p ivar_16 (Some (b, g')) sT zc flush)
     = HarnessFacts.leave_tail flush
         (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR s0 r0) b g') (ic_outbuf (Infl6B.cR c0 r0))
            (ic_next_out (Infl6B.cR c0 r0)) (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))))
         (Infl6B.cR c0 r0) r0) ->
  ZiSeqR.rqp (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6C.sL (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) (Z.to_N t) g)
                (ic_outbuf (Infl6B.cR c0 r0)) (ir_put r0) (ir_out r0 - ir_left r0))
  = ZiSeqR.rqp sT.
Proof.
  intros v sT zc flush s0 c0 r0 t g HI HO EGT.
  pose proof (EGT (Z.to_N t) g) as EG.
  destruct (Infl6B.cR_fields c0 r0) as (Q01 & Q02 & Q03 & Q04 & _).
  rewrite (Infl6C.leave_tail_eq v flush _ (Infl6B.cR c0 r0) r0 Q01 Q04 Q03 HI HO) in EG.
  destruct (uw_sL_commW (Z.to_N t) g (ic_outbuf (Infl6B.cR c0 r0)) (ic_next_out (Infl6B.cR c0 r0))
              (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))) v (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0)
    as (C1 & C2).
  rewrite C1, C2 in EG. rewrite Q03, Q04, (ZIface.wrap32_id (ir_out r0 - ir_left r0) HO) in EG.
  pose proof (ZiKeepRq.inflate_p_rqp ivar_16 (Some (Z.to_N t, g)) sT zc flush) as K.
  (* (C) the conversion cure (                 ; the statement is untouched): the laid line was `rewrite EG in K.
     cbn [fst snd] in K. exact K.`: the cbn leaves no trace, so at Qed the kernel met `fst (uw_core .., zret ..)`
     against the goal's `uw_core ..` and unfolded uw_core (Qed 22 s). The projection is now a rewrite with a local
     equation on variables *)
  assert (FP : forall (p : inflate_state) (q : ZRet), fst (p, q) = p) by reflexivity.
  rewrite EG, FP in K. exact K.
Qed.

Lemma w_grant_rqpmA : forall (req garb : Z -> Z -> Z) ist zc flush hd wh hd1 (rq t : Z) so1,
  (forall g, InflateHead.inflate_hm ivar_16 (hooksD req garb) ist zc flush hd g
             = Prog.MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (A_infwWm.HW.hk_ans garb g)), hd1),
                          A_infwWm.HW.hk_after req rq 1 g)) ->
  let X := A_infwWm.kfWA flush wh hd1 t garb (Some so1) in
  ZiSeqR.rqp (fst (fst X)) = ZiSeqR.rqp ist.
Proof.
  intros req garb ist zc flush hd wh hd1 rq t so1 EALL. cbv zeta.
  unfold A_infwWm.kfWA. cbv beta iota. cbn [fst].
  set (a := Some (Z.to_N t, garb t)).
  set (gg := mkG t 0 [] []).
  assert (HA : A_infwWm.HW.hk_ans garb gg = a).
  { unfold A_infwWm.HW.hk_ans, gg. cbn [zg_sched32 zg_cfg zg_tick].
    assert (AB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.aef_bit 0
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.sched_ext []) t = false).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.aef_bit.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslState.sched_ext
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslBytes.lengthN].
      destruct (t <? 32); [apply Z.testbit_0_l|]. cbv zeta.
      replace ((Z.to_N ((t - 32) / 8) <? 0)%N) with false; [reflexivity|]. symmetry. apply N.ltb_ge. lia. }
    rewrite AB. reflexivity. }
  pose proof (EALL gg) as E. rewrite HA in E. revert E.
  destruct (HB.lv_fin flush wh (HB.lv_so flush wh a)) as [sx zx]. intros E. cbn [fst].
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

(** ** the granted states' block ids and head; the socket's twin is the grant with other window bytes *)
Lemma uw_blksW : forall s b g src e cp,
  is_self_blk (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = is_self_blk s
  /\ is_window_blk (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = Some b
  /\ is_head (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = is_head s
  /\ is_wbits (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = is_wbits s.
Proof.
  intros s b g src e cp. unfold HarnessFacts.uw_core. cbv zeta.
  repeat (match goal with |- context [if ?c then _ else _] =>
            lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: repeat split; reflexivity.
Qed.

Lemma win_wsizeW : forall s a v, iset_wsize (iset_window s a) v = iset_window (iset_wsize s v) a. Proof. reflexivity. Qed.
Lemma win_whaveW : forall s a v, iset_whave (iset_window s a) v = iset_window (iset_whave s v) a. Proof. reflexivity. Qed.
Lemma win_wnextW : forall s a v, iset_wnext (iset_window s a) v = iset_window (iset_wnext s v) a. Proof. reflexivity. Qed.
Lemma win_windowW : forall s a a', iset_window (iset_window s a) a' = iset_window s a'. Proof. reflexivity. Qed.
Lemma win_is_wsizeW : forall s a, is_wsize (iset_window s a) = is_wsize s. Proof. reflexivity. Qed.
Lemma win_is_wbitsW : forall s a, is_wbits (iset_window s a) = is_wbits s. Proof. reflexivity. Qed.
Lemma win_is_whaveW : forall s a, is_whave (iset_window s a) = is_whave s. Proof. reflexivity. Qed.
Lemma win_is_wnextW : forall s a, is_wnext (iset_window s a) = is_wnext s. Proof. reflexivity. Qed.
Create HintDb windb.
#[local] Hint Rewrite win_wsizeW win_whaveW win_wnextW win_windowW win_is_wsizeW win_is_wbitsW win_is_whaveW
  win_is_wnextW : windb.

(*           SPEED (r2 port): as uw_core_totW, through uw_restW *)
Lemma if_winW : forall (b : bool) x y a, (if b then iset_window x a else iset_window y a) = iset_window (if b then x else y) a.
Proof. destruct b; reflexivity. Qed.
Lemma rest_winW : forall X w src e cp, exists w',
  uw_restW (iset_window X w) src e cp = iset_window (uw_restW X src e cp) w'.
Proof.
  intros X w src e cp. exists (is_window (uw_restW (iset_window X w) src e cp)).
  unfold uw_restW. cbv zeta. autorewrite with windb.
  repeat (match goal with |- context [if ?c then _ else _] =>
            lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end;
          cbv beta iota; autorewrite with windb).
  all: reflexivity.
Qed.
Lemma uw_core_winW : forall X w src e cp, exists w',
  HarnessFacts.uw_core (iset_window X w) src e cp = iset_window (HarnessFacts.uw_core X src e cp) w'.
Proof.
  intros X w src e cp. rewrite !uw_core_restW.
  rewrite win_is_wsizeW, win_is_wbitsW, win_wsizeW, win_wnextW, win_whaveW, if_winW.
  apply rest_winW.
Qed.

(** isk_invA at a state with a window block (A_infwX6.isk_invA_of_car without a window on the entry's side) *)
Lemma isk_invA_winW : forall s s0 S W pv bw, InflateCarDef.CAR s -> ZiRepA.isk_invA s0 S 0 pv ->
  is_window_blk s = Some bw -> W <> 0 -> W mod 16 = 0 -> AddrA.img_hi <= W -> W + arr_len (is_window s) <= 2 ^ 47 ->
  LayoutA.amem_rng W (arr_len (is_window s)) ->
  ZiRepA.isk_invA s S W pv.
Proof.
  intros s s0 S W pv bw CR IV EWB HW W16 WI WL WA.
  pose proof CR as (((SR & _ & WN) & SI & _) & _ & WB15 & _).
  unfold InflateInv.SRNGq in SR. unfold InflateInv.sinv in SI. cbv zeta in SI.
  cbn [iset_head is_mode is_wbits is_wsize is_whave is_wnext is_window is_window_blk] in SR, SI, WN.
  destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & A9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & A34 & _).
  destruct SI as (S1 & S2 & _).
  unfold ZiRepA.isk_invA in *. destruct IV as (V1 & V2 & V3 & V4 & V5 & V6 & _).
  rewrite EWB in WN. destruct WN as (WLn & WS).
  split; [exact V1|]. split; [exact V2|]. split; [exact V3|]. split; [exact V4|]. split; [exact V5|]. split; [exact V6|].
  split; [split; [intros E; exfalso; exact (HW E) | rewrite EWB; discriminate]|].
  split.
  { intros _. split; [lia|]. split; [exact WLn|]. split; [exact W16|]. split; [exact WI|]. split; [exact WL | exact WA]. }
  split.
  { destruct WS as [WS|WS]; [left; exact WS| right]. split; [exact HW| rewrite WLn; exact WS]. }
  split; [intros _; lia| exact A34].
Qed.
