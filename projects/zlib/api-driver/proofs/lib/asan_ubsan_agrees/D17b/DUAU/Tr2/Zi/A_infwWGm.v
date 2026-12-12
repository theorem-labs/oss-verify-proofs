(*           (                helper, Zi inflate_stmtA chain), AU SPEED EDITION of                             the
   Both-route port (port_r4 +             + retarget_r5 +             over Both D17b/Both/DUA/Zi/A_infwWGm.v
           ) failed      (Qed 28 s). This text is          's placed ASan twin                             (md5
           ,      ) word for word (    copy: its image-free speed edits uw_restW / rest_totW / rest_chkW / rest_winW and
   the conversion cure of w_grant_modelA), with only its image / path lines moved to AU: the Require lines of
   Zi.A_infwWm / ZiRepA / AddrAU / LayoutA (DUA -> DUAU) and AddrA.img_hi -> AddrAU.img_hi (                 ). *)
(* g-residue (inflate() G6 case G, the model side,           ): the hooked call's granted result (A_infwWm.kfWA at a
   Some) against the machine's state after updatewindow (the UWC socket r4 names it: uw_core over uw_fresh at the
   leave's state, any garbage):
   - SEQ_transW: SEQ is transitive (every liveness test reads the core: mode, flags, wrap);
   - uw_fieldsW, uw_iset_totalW, uw_iset_checkW, uw_sL_commW: updatewindow's fresh window and copy commute with the
     leave's totals and check (InflA's leave runs the tail before updatewindow, inflate.c after);
   - w_grant_modelA: the granted result's state is a SEQ twin's of that machine state, its return record the leave's
     (cL at retv); the twin's grant is J6A's (InflA_CallWb's), and both grants carry the same block (SEQ_INFL16G). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Inflate InflateArms InflateHead GzHeader Prog HarnessFacts InflateInvApi InflateHmBridge InflateIeq InflateIeqApi InflateIeqHarness InflateIeq16 InflateCarDef InflateInvCall InflateArms InflateCarInflate InflateResFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6 Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR ZiKeepRq.   (* zlib 1.4: the requested pair (w_grant_rqp*A) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepQ.               (* ihm_rq: the hooked inflate keeps the pair *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwWm ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.   (* LAST *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_infwWGm () := KReplay.lz_vm "##U2I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tRk6ZIface3arrC!t@+4Init5Logic8eq_ind_rC!ulx9is_windowI!tL72eq!v$/!s@$9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3leb!u,y8is_wsize!t,y:iset_total!t/~_whav!u8~t_wnext!t/y;!t/%!yQ$!{ss8arr_blitK!}:?1!z6=subC!zs<negb!sa=eqb!uEs6wrap32!|5>t!|5~!xr~!t,$!{&$!uQ<addK!#3_:1C<!tdZ4D17b4DUAU3Tr22Zi9A_infwWGm:to!|g&W!t,w=tot_!#4'&!t0~s!u:~!u:+next!t0x>!t0'!~}$W!xV}!u8|;!t,$!u5}8uw_restW!#8M~check!wCxchk!z_~=chk!|s~!t0/!u:~!u:&!|s}!t0'!|s~!xV$!|s}!t,$!u5&!{nk4Prog3blk!|hmHarnessFacts8uw_fresh!#GV73and!#J;m!#BP2_self_!uRp!#Dc5!#G~o!#A:%5shl32!#CV?!sD>8positive03!#@X}bits!#LZ;6option!xK{=!~#+_blkK!tTC1!tTy7is_hea!#C98!{B$1!|dy7uw_core".
Open Scope Z_scope.

Module HB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.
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
  ltac2:(KReplay.run1z (kr_t_A_infwWGm ()) [] "#${ep%1p%2p%3p%4p%5p'2g0000S10g001VS11g0024S12Q11Q!s4$3HS13Q12g003fS14f4O1!s5%5FS15Q!sa$5`S16!s1%6@S17g006]S18g008<S19f5f4O2S1:O1S1;f1O2S1<g009]S1=g00;>S1>g00<_S1?Q1:g00>AS1@Q11f0g00?ZS1Af3g00@8S1Bf2Q1;O2S1CQ1;O6O2S1DQ1AO2Q18Q1DO1O2Q!t^'@US1Eg00A3S1Fg00APS1GQ1Bf1!sI$1g00BgS1Hf1Q!s>$Q1;g00CDS1IQ!t~%JO2O1S1KO2f1Q1Kn010!s#$2!vY%L!sE%M!tO$O1Q1=Q1>Q1?!s%$:Q!u;&Q1Jf3Q1Bf2!ut%NQ1L!u0%O!sI%Q14Q1OO1Q1A!sO&Q1MO!s'$!sM$P!s5&8Q1P!uW,Q1Hg00DcS1Q!s7'FQ1I!tP$OQ1Gg00FBS1R!s:$!t+$!t}$O2S1SO1!st$S!st%>Q1S!vb&S!uY-101S1TO1S1U!sT$T!sT%=Q1T!vN$RQ1U!s{+Q1T!sa1!s4<001Q19!u%'7Q18f5O1!v9%V!va+f5!v:+f5!v91!sV$O!s/+!vA$W!u6$S1X!tx$W!u]%Y!t3'E!v9$!xi/Q!xd/!sn$Q1I!s~%O1S1ZO2S1[f1Q1Z!xb3\!sH%]!xb&S1^!xe/!u,4!s{$f3Q1NQ1\O6S1_O2S1`!xg-`!uT1]O2S1aQ1]!uO%b!s8&c!uO$b!uO%d!xp+Q!xk6`!wd'I!t'&\!xf'eO1S1f!sp$e!s8%g!sX$e!v\&hQ1e!xo3iO1S1j!sZ$i!xo+i!t1'j!t++Q1i!xo?S1k!xr1!~t%lO3i201apB0120Q13!v4$I!#3p$1Q15!uQ$!uW%<!w/-:!y47!~q,m!~q,m!|@/!xwB;f0!xB%n!~O%n!xk3o!sE%p!~O?!tb&f0!xd&o!ta%q!xa-q!xa1pO!s'$!sM$r!s5&8Q1r!~J0!xX7q!xX-!sz$o!xX's!~@&s!~@+s!v1&s!w^3tO1S1u!sT$t!xO+t!t$'u!s{+Q1t!~@J101Q!xH%11z!xH$1!xH'8!xH87f0f!tH'!xN>Bf2f0O2f0!vI%v!xS,v!xSLf0!~G0w!xW%w!xW3x!sE%y!xWF!~B1x!tj%z!x\-z!x\1yO!s'$!sM${!s5&8Q1{!x\Dz!x\-!sz$x!x\'|!x\&|!x\+|!v:&|!x\3}O1S1~!sT$}!x\+}!t$'~!s{+Q1}!#7vNlO3!xW-0Q19Q1?f4!vG,!xe$Af2!w\&!xv$!up$!s/$6S20O2S21f3O2S22!si$!y8/!#8g%f0!#4X$23Q18f0!vQ/^!wj4_O2S2!tQ,Q24!wO+!#6^'25Q1]!wH%25!wHC24!wH,!ss%!#6X&26!wH%26!wH'26!wH%26!wH227O1S28!sT$7!wH'27!t$&28!#6O+27!wHRi221i!wM$2!wM@If4O1!wQ&f!w>$9!|6,0!#;\+!sS,!{t$2:O2f0Q2:!|;22;O6S2<O2S2=!x-%>!x-;!t_$Wf4O2S2?!}u+2?O1S2@O2S2A!x=5f0!u5,0!x06B!x0,B!x0B!uS&RQ1I!sq%!x-+C!x-&C!x-+C!x-&C!ud3DO1S2E!sT$D!x-+D!x-'E!x--D!|PW!x%0Q2=!z~->O1S2F!|U/!#5$%2;!wg%GO2S2HQ2GO6S2IO2S2J!wW%K!wW6!w24f0!vh'!|h1!#4;79Q1`!x6%L!{{-L!vs+S2MO2S2N!vv&N!vv+N!vv&N!{~3OO1S2P!sT$O!vv+O!vv'P!vv-O!sa3Q!vk1!vyG>Q21!#3R%R!vB%S!zs8f0Q2@!#3l5!wd$!#CN-!ur%!zZ2T!vA%U!za,UO1S2VO2Q!u'01!u'LJQ!xT%W!u'%X!u'8!sS$Xf4O2!u3$S2Y!u6/f0Q!tP_=!x^-!zP$Z!z>+[O2S2\!th%]!th6!tV1!sw'T!v<$!t|%VO2S2^!z8;!}k%!z]'23f0!}S3_O1S2`!w0$_!y[+_!y['`!y[-_!us00!v%X\!yX$f3O2!ucB!uI=!sq&1`Q!|?%a!yH%b!|F&bO1S2cO2S2df0Q2b!tg1S2eO1S2f!sQ$e!uf+e!uf'f!uf-e!#4;b=Q2R!t7$!xY$g!un;f0!umB2d!v]'a!v]%!ug$h!uS1!~5$iO1S2j!tB$!#KA'2!#KA&2!#KA,2!#KA1S2k!uVXW!t:$KO1S2l!xF<!sR%1X!|i$!u3%m!ui+f0Q2!#LW1!tJA2Q14Q2=O1S2n!s4$!y[2!t%,!tG'>!#4$-f0!#3z3o!#3s'19Q2of4!vC%!|n%!v6J!#NH+Q2\O!#I#4!tg8!#QY$9Q1b!tB/S2p!{b8f0Q2cO2Q!xh8qO1S2r!wT$q!xh+!#L\&2r!xh-q!{=W1!uU-!wA$s!uXB!u::!#Sx1f0!#?8,t!#Hb%9Q2t!u~%u!u@%!{b%t!{b+Q2u!uu3vO1S2w!uu$v!uu+v!uu'w!uu-v!uu`8Q21O1S2x!uu6!{M'f0!tu&!v'Ef!xo'e!ug%y!ug+h!s7%zQ2y!ub3{O1S2|!tZ${!ub+{!ub'|!ub-{!sa3}!ueT!#B0-2n!#B$$!#Ag%O2S2~O1S30!v':Y!u:$31!{^5!vA+!t`W!#<@,2s!#<8%O2S32O1S33!tZ6!tP3d!tf%4!w[;f0O2Q!wA735O1S36Q18Q3!#Lj%=Q35!t[&36!wA,35!y}Z7!#Je%f0O2S37!te$6!uG/f0!#5,-f6!#Ia+6!#B,$4Q1Bf3Q18f!#Mq%!s/%6O2S38!#J`'38!vS%9f5O!#U^6!s:%1Q1Hf2!s9%!so&Q1I!t#%O1S3:O2f2Q3!#LN23!#@l$3<!#Uc%S3=!#720!u-5!s{$!u2&f2O2S3>Q3!#]2$3?!#Db+3?!u[03<O2Q3<!sM%@!s5%18Q3@!uS%A!uS/!#4663?!#By+!t%$3!yd+B!#4<$3B!s5%C!#45%3B!#G&$3D!t&%9Q3Bf5O2!y@3EO1S3F!sh$E!y@+E!y@'F!t7+Q3E!y@O9!xs+3!#g7&3=Q3A!u[63CQ3DQ3B!th3GO1S3H!th$G!th+G!th'H!th-G!thMf5O2O3f0g00F_S3I!tO$!t'$!zx$31Q31O3eQ1[!{85!z603!z6%!#aB$!z5'7!y8%7!z5'J!z-3K!s>%L!z-+M!z-37!z-,!st,f5Q1Bf4f3O2S3NQ3K!y_%!#m{,3!#m{%!sO%Q3LO2Q3!#nJ$3P!s5%18Q3P!y;%Qf6!z-BO!z--OO1Q!u0%O2S3R!z-&R!s5%S!z-'R!z-&T!t&%9Q3Rf6!z-5UO1S3V!sh$U!xD+U!xD'V!t7+Q3U!xD?!yx+Q3MQ3Q!ym7SQ3TQ3R!tO3WO1S3X!tO$W!tO+W!tO'X!tO-W!tO?f6!y_%!#4;0f2!xE%Y!xO+Z!y^5!#5p0Q1?f8!xc,8!xc%8O1f6Q1B!#vb%3[f4!x;%\!xb-\!xb%!sN%!tQ&4!#C$$S3]O2Q3!#Dg$3^Q3!#Dg%3^!w}%_f7!xpB\!xp-\O1!#D#&S3`!xo&`O1S3aO2S3b!xr'`!xr&cf7O2S3d!xu$`!s3%e!{r3fO1S3g!sq$f!wO+f!wO'g!t?'Q3f!xwHf0Q3_!xv7bQ3cQ3`!tM3hO1S3i!tM$h!tM+h!tM'i!tM,h!xu@7!xu&!#3Q$!~'J3Nf3!w`%j!x=-j!}y0!#3m%f3!x=%kO2Q3k!s[%lQ!s5$18Q3lO1O2f!s<$m!#4t+mQ3mO3e!x<-j!x<-jO1!s|%O2S3n!x<&n!s5%o!zm5!vl/!zy&>!#=k%9!uV,9!uV%9O1f7Q1Bf6f5O2S3pf5!u&%!#o7,3qO!#7-$!t@$r!yJ&sf8O2S3t!yJ$r!s3%u!w{3vO1S3w!u#$!#Ge'3!#Ge&3w!s|'Q3v!#35:!uC13sQ3r!t33xO1S3y!t3$x!t3+x!t3'y!t3,x!xz28!~q'!#Cc$QQ3cO1S3z!#Cq3Hf0!t,$!#qL'3!#qL%f0!t+%S3{O2Q3t!ti1!u<33sO1S3|!sq$s!vl%}!st$s!t{'|!su'~O2S40Q3!#s&00!w,$41!#F;4!u0$42!u05Q3|f0!u'+3~!tu3100Q!sw2!{}'3c!te'z!#4S%43O2S44!#4:$!#T=03}f0!uw5!t$+2!tY$zQ42O2S45!zt5!#6c/!zk$!#r:,:!zk%:O1f8Q1Bf7!|P$46f6!zk$47!zk,47O!#8:$1O2S4!#En$S49!sG'QQ49!sG/:f9!#;D$49f9!#;D10!#4Z-4:Q49!wS29!#3R24!wg&;!~9+4;Q4;O3e!sJ&3t!~S,tQ3tO3ei231bn0112301!zW%pB2123!wI$dQ43O2g00G9S4<Q3cf7Q43O3O!#JK$dO1S4=g00HXS4>!sE$O2O6!z'$!sB$?g00J:S4@!sB-!y614?Q4=!y7&d!vE&4?!#6M+d!v2:Q45Q44Q3c!v327O2O3e!|b-`O1S4A!|b<u!|b+uQ!|T%u!|TBrO1S4B!sc$r!x4%C!sf$r!u4'B!|T&4DO2S4E!#390!|T+F!|T23a!|L64B!|L+uQ4D!tm3!|L$F!|L9!$+'&4A!|L'GO2S4H!|L74Cf0!uo5!t$+!|L$4AQ3aO2S4I!|L>48!{P-8!{P/J!{P+8!{PBJQ48!{PDE!vc%K!{P,KQ4K!{P-u!{P,uQ3uO3e!{K<eQ4GO2Q4<Q3`f7Q4G!{F+eO1S4LQ4>!#?}%!{A&!s=$MQ4@!s=-!w~2MQ4L!x#&!#e[&4M!{<,e!{<<IQ4H!#?e0!{<,!u89!#<i8Q3oQ!#BE%n!#44%N!#H9'n!#H91000S4OO1S4PQ18Q4!#q,'4!#IO&4P!#>B&Q4!#q+1Q!#;s6Q3oQ4NQ3!$/_24QO1S4R!t4$Q!t4+Q!t4'R!t4,!#nR1!#Gg$!uyE3ZQ1!#TAH3>f2!#7f$S!#B4+4S!#T70YO2Q3Y!sM%T!s5%18Q4T!{;%U!#T7B4S!#8i,SO1!#Ig$O2S4V!#B#$4V!s5%W!ws&4V!ws&X!#T6&4V!#T61!ve$YO1S4Z!sh$Y!ve+Y!ve'Z!t6'Q4Y!ve1!x%;3ZQ4U!u@64WQ4XQ4V!tN3[O1S4\!tN$[!tN+[!tN'\!tN,[!tN?!#Se$e!#Z@13:!#4^$!$;`'4^!#3y=!#M+C3!te%BQ18!s?-!t#%_!xH%!#wd,4`!#M<6Q4_!sW%aO2Q4a!s\%bQ!s5$18Q4!$<=$4c!#M=B4!$<A,!t8$!s~%O2S4d!y#&dO1S4eO2S4f!y&'d!y&&gf7O2S4h!y,$d!s3%!#oW24jO1S4k!sq$j!w`+!#IF&4k!t@+Q4j!y1Hf0Q4c!y07fQ4gQ4d!tN3lO1S4m!tN$l!tN+l!tN'm!tN-l!y1@!#M@YQ3J!wd%n!xB-n!#MA6Q3!$Hc$4oO2Q4!$<K$4pQ!s5$18Q4pO!#MB&4q!#9]+qQ4q!#MB/4n!xA-nO1!s}&O2S4r!xA&!#>e%s!{+5!#MCU3p!{5,!s?,!u@%t!u;%u!t`-uO1Q4t!t`'!$;0$S4w!#<,$x!y`$v!s3%!#g<24zO1S4{!u8$z!x8+!$92&4{!s}+Q4z!#8`Ef0Q4wQ4!#N$1S4|O1S4}!t4$|!t4+|!t4'}!t4-!$9y1!#MV44gO1S4~!#Cr:4!#N]'4!#N]%f0!t,&S50O2Q4x!u>A4wO1S5!xB%w!vo$5!su%w!t}&5!w2'S53O2S54Q4w!u'5S55!#MX4!u2$56!#D2551!#D2&4xQ53!tv7!sw2!#Bl'g!ve'~!#4o&57O2S58!#D3652f0!t%10!t%/!#D3$~Q56O2S59!{25!#MYL46!{%,!s?,!tn%:!{%$5;!{%,5;O1Q5:!{%&5!#kC$S5!$,T'QQ5=!sH0>!#EA&5=!#EA3!#5-/5>Q5=!wf2!#EA354!wz%?!~b+5?Q5?!#EA+4x!~|,xQ4x!#EA=4hQ57!#EA$4gf7Q57!#EA&4hO1S5@Q4>!s@$!#EA&!s=%AQ4@!s=-!y52AQ5@!y6&!#\~&5A!#6e,h!{;;59Q58Q4g!#6w6!#MX,4dO1S5B!|d<y!|d+yQ!|U%y!|UBvO1S5C!sc$v!wy%D!sf$!#Z8&5C!|U+EO2S5F!#3=3!wY%G!|U24e!|M7C!|M+yQ5E!tn7!so2!|M+!#QF&5B!|M+HO2S5I!|M8Df0!t%10!t%/!|M$5BQ4eO2S5J!|M>5<!{@-<!{@0K!{@+<!{@BKQ5<!{@DF!ve%L!{@,LQ5L!{@-y!{@,yQ4y!{@?iQ5H!{@&df7Q5H!{@+iO1S5M!{@$d!{@-!s=$N!{@$d!{@:NQ5M!x%&!$1c&5N!{@-i!{@<JQ5I!#@&3!#M\V4sQ!#Bc%!#bW%5O!#M\&4r!#no55PO1S5QQ18Q5!$_I%=Q5P!u4'Q!#>\'Q5P!|4A!tN+5OQ4r!t53RO1S5S!t5$R!t5+R!t5'S!t5-!#o81!#M^J4!$3,1!#M^>Q3!#7\%T!#BR+5T!#M_/4]O2Q4!#mv$5U!s5%18Q5U!{?%V!#M_B5T!#8_,TO1!#JC%O2S5W!#BD$5!$`:$5X!ww&5!$`X%5Y!#M`&5W!#zp55ZO1S5[!sh$Z!vh+Z!vh'[!t7+Q5Z!sa1!x,;4^Q5V!uB65XQ5YQ5!#s,1S5\O1S5]!tO$\!tO+!#p]&5]!tO-\!tO?!#Mb%!{DE^Q!$+Q8g!$+J75^O1S5_!tm$^!tm+^!tm'_!$+J+5^!v>Dkf4!ts>8Q19Q32!#UY$Q4>!s2'6!sA&2~!sA,!s2&6Q2g!s5$1!s5'Zg00K\S5`Q!$PR$O6Q1IQ2]O1Q5`Q!$E&$O6Q2Fg00M>S5a!sN-=Q2XQ2l!#4u$2Wf3Q2l!#4u$=Q2SQ2g!s@&Rf3Q2g!s@%>Q2!#Q^$g00NaS5b!t2$Q1A!sE+>Q2[O2Q5b!t8$Q2[!s@+KQ2G!s@&Jf3Q2G!s@+2!sy$!s@$1!st-?!st$I!t;$P@S5c!sy&I!sE'19!#~5%5dQ2<O2Q5cf4f3Q2<!sH'5dQ20!s?-0!#7N&5dO1S5eQ4>!si%!vW%!s<%fQ5`!s<,4!s<&gQ5a!s<,!yy/7Q5e!#<d&!#3F$5d!~y&5g!$Q,,5eO2Q5e!~t%h!uj%18Q5!#v`%!ss%!#Ur,!t/%!$V\/5eQ5f!#=2$iO2f0Q5!#8d-000S5j!sE%k!#VM%!#5'-!tf05ff2Q29Q5j!t_%l!#4|,lO!$\d-5kO2Q5!#v]$5m!s5%18Q5!$gI/!#4u7l!#4u,lO1Q!tk%O2S5!#vX%5n!sj%>Q5!#`F$Q5n!}I3oO1S5p!sT$o!}I+o!}I'p!s{+Q5o!}I?!#4o:37!{W$RQ2x!wL22G!vb12~!{$%30!um>32O1Q33!uK%3!{@&3!#7-3qO1S5r!uK$!$C0'5!#xU&5r!$:o'Q5!$C0M!z[$3e!z\%g00Q`S5sQ5df2f1f0O4Q19Q5sf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271t!s1$7i281s!s1$8o").
Qed.
Lemma rest_chkW : forall s t src e cp, uw_restW (iset_check s t) src e cp = iset_check (uw_restW s src e cp) t.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_infwWGm ()) [] "#${ep%1p%2p%3p%4p%5p'2g0000S10g001VS11g0024S12Q11Q!s4$3HS13Q12g003fS14f4O1!s5%5FS15Q!sa$5`S16!s1%6@S17g006]S18g00S=S19f5f4O2S1:O1S1;f1O2S1<g009]S1=g00;>S1>g00<_S1?Q1:g00>AS1@Q11f0g00?ZS1Af3g00@8S1Bf2Q1;O2S1CQ1;O6O2S1DQ1AO2Q18Q1DO1O2Q!t^'@US1Eg00A3S1Fg00APS1GQ1Bf1!sI$1g00BgS1Hf1Q!s>$Q1;g00CDS1IQ!t~%JO2O1S1KO2f1Q1Kn010!s#$2!vY%L!sE%M!tO$O1Q1=Q1>Q1?!s%$:Q!u;&Q1Jf3Q1Bf2!ut%NQ1L!u0%O!sI%Q14Q1OO1Q1A!sO&Q1MO!s'$!sM$P!s5&8Q1P!uW,Q1Hg00DcS1Q!s7'FQ1I!tP$OQ1Gg00FBS1R!s:$!t+$!t}$O2S1SO1!st$S!st%>Q1S!vb&S!uY-101S1TO1S1U!sT$T!sT%=Q1T!vN$RQ1U!s{+Q1T!sa1!s4<001Q19!u%'7Q18f5O1!v9%V!va+f5!v:+f5!v91!sV$O!s/+!vA$W!u6$S1X!tx$W!u]%Y!t3'E!v9$!xi/Q!xd/!sn$Q1I!s~%O1S1ZO2S1[f1Q1Z!xb3\!sH%]!xb&S1^!xe/!u,4!s{$f3Q1NQ1\O6S1_O2S1`!xg-`!uT1]O2S1aQ1]!uO%b!s8&c!uO$b!uO%d!xp+Q!xk6`!wd'I!t'&\!xf'eO1S1f!sp$e!s8%g!sX$e!v\&hQ1e!xo3iO1S1j!sZ$i!xo+i!t1'j!t++Q1i!xo?S1k!xr1!~t%lO3i201apB0120Q13!v4$I!#3p$1Q15!uQ$!uW%<!w/-:!y47!~q,m!~q,m!|@/!xwB;f0!xB%n!~O%n!xk3o!sE%p!~O?!tb&f0!xd&o!ta%q!xa-q!xa1pO!s'$!sM$r!s5&8Q1r!~J0!xX7q!xX-!sz$o!xX's!~@&s!~@+s!v1&s!w^3tO1S1u!sT$t!xO+t!t$'u!s{+Q1t!~@J101Q!xH%11z!xH$1!xH'8!xH87f0f!tH'!xN>Bf2f0O2f0!vI%v!xS,v!xSLf0!~G0w!xW%w!xW3x!sE%y!xWF!~B1x!tj%z!x\-z!x\1yO!s'$!sM${!s5&8Q1{!x\Dz!x\-!sz$x!x\'|!x\&|!x\+|!v:&|!x\3}O1S1~!sT$}!x\+}!t$'~!s{+Q1}!#7vNlO3!xW-0Q19Q1?f4!vG,!xe$Af2!w\&!xv$!up$!s/$6S20O2S21f3O2S22!si$!y8/!#8g%f0!#4X$23Q18f0!vQ/^!wj4_O2S2!tQ,Q24!wO+!#6^'25Q1]!wH%25!wHC24!wH,!ss%!#6X&26!wH%26!wH'26!wH%26!wH227O1S28!sT$7!wH'27!t$&28!#6O+27!wHRi221i!wM$2!wM@If4O1!wQ&f!w>$9!|6,0!#;\+!sS,!{t$2:O2f0Q2:!|;22;O6S2<O2S2=!x-%>!x-;!t_$Wf4O2S2?!}u+2?O1S2@O2S2A!x=5f0!u5,0!x06B!x0,B!x0B!uS&RQ1I!sq%!x-+C!x-&C!x-+C!x-&C!ud3DO1S2E!sT$D!x-+D!x-'E!x--D!|PW!x%0Q2=!z~->O1S2F!|U/!#5$%2;!wg%GO2S2HQ2GO6S2IO2S2J!wW%K!wW6!w24f0!vh'!|h1!#4;79Q1`!x6%L!{{-L!vs+S2MO2S2N!vv&N!vv+N!vv&N!{~3OO1S2P!sT$O!vv+O!vv'P!vv-O!sa3Q!vk1!vyG>Q21!#3R%R!vB%S!zs8f0Q2@!#3l5!wd$!#CN-!ur%!zZ2T!vA%U!za,UO1S2VO2Q!u'01!u'LJQ!xT%W!u'%X!u'8!sS$Xf4O2!u3$S2Y!u6/f0Q!tP_=!x^-!zP$Z!z>+[O2S2\!th%]!th6!tV1!sw'T!v<$!t|%VO2S2^!z8;!}k%!z]'23f0!}S3_O1S2`!w0$_!y[+_!y['`!y[-_!us00!v%X\!yX$f3O2!ucB!uI=!sq&1`Q!|?%a!yH%b!|F&bO1S2cO2S2df0Q2b!tg1S2eO1S2f!sQ$e!uf+e!uf'f!uf-e!#4;b=Q2R!t7$!xY$g!un;f0!umB2d!v]'a!v]%!ug$h!uS1!~5$iO1S2j!tB$!#KA'2!#KA&2!#KA,2!#KA1S2k!uVXW!t:$KO1S2l!xF<!sR%1X!|i$!u3%m!ui+f0Q2!#LW1!tJA2Q14Q2=O1S2n!s4$!y[2!t%,!tG'>!#4$-f0!#3z3o!#3s'19Q2of4!vC%!|n%!v6J!#NH+Q2\O!#I#4!tg8!#QY$9Q1b!tB/S2p!{b8f0Q2cO2Q!xh8qO1S2r!wT$q!xh+!#L\&2r!xh-q!{=W1!uU-!wA$s!uXB!u::!#Sx1f0!#?8,t!#Hb%9Q2t!u~%u!u@%!{b%t!{b+Q2u!uu3vO1S2w!uu$v!uu+v!uu'w!uu-v!uu`8Q21O1S2x!uu6!{M'f0!tu&!v'Ef!xo'e!ug%y!ug+h!s7%zQ2y!ub3{O1S2|!tZ${!ub+{!ub'|!ub-{!sa3}!ueT!#B0-2n!#B$$!#Ag%O2S2~O1S30!v':Y!u:$31!{^5!vA+!t`W!#<@,2s!#<8%O2S32O1S33!tZ6!tP3d!tf%4!w[;f0O2Q!wA735O1S36Q18Q3!#Lj%=Q35!t[&36!wA,35!y}Z7!#Je%f0O2S37!te$6!uG/f0!#5,-f6!#Ia+6!#B,$4Q1Bf3Q18f!#Mq%!s/%6O2S38!#J`'38!vS%9f5O!#U^6!s:%1Q1Hf2!s9%!so&Q1I!t#%O1S3:O2f2Q3!#LN23!#@l$3<!#Uc%S3=!#720!u-5!s{$!u2&f2O2S3>Q3!#]2$3?!#Db+3?!u[03<O2Q3<!sM%@!s5%18Q3@!uS%A!uS/!#4663?!#By+!t%$3!yd+B!#4<$3B!s5%C!#45%3B!#G&$3D!t&%9Q3Bf5O2!y@3EO1S3F!sh$E!y@+E!y@'F!t7+Q3E!y@O9!xs+3!#g7&3=Q3A!u[63CQ3DQ3B!th3GO1S3H!th$G!th+G!th'H!th-G!thMf5O2O3f0g00F_S3I!tO$!t'$!zx$31Q31O3eQ1[!{85!z603!z6%!#aB$!z5'7!y8%7!z5'J!z-3K!s>%L!z-+M!z-37!z-,!st,f5Q1Bf4f3O2S3NQ3K!y_%!#m{,3!#m{%!sO%Q3LO2Q3!#nJ$3P!s5%18Q3P!y;%Qf6!z-BO!z--OO1Q!u0%O2S3R!z-&R!s5%S!z-'R!z-&T!t&%9Q3Rf6!z-5UO1S3V!sh$U!xD+U!xD'V!t7+Q3U!xD?!yx+Q3MQ3Q!ym7SQ3TQ3R!tO3WO1S3X!tO$W!tO+W!tO'X!tO-W!tO?f6!y_%!#4;0f2!xE%Y!xO+Z!y^5!#5p0Q1?f8!xc,8!xc%8O1f6Q1B!#vb%3[f4!x;%\!xb-\!xb%!sN%!tQ&4!#C$$S3]O2Q3!#Dg$3^Q3!#Dg%3^!w}%_f7!xpB\!xp-\O1!#D#&S3`!xo&`O1S3aO2S3b!xr'`!xr&cf7O2S3d!xu$`!s3%e!{r3fO1S3g!sq$f!wO+f!wO'g!t?'Q3f!xwHf0Q3_!xv7bQ3cQ3`!tM3hO1S3i!tM$h!tM+h!tM'i!tM,h!xu@7!xu&!#3Q$!~'J3Nf3!w`%j!x=-j!}y0!#3m%f3!x=%kO2Q3k!s[%lQ!s5$18Q3lO1O2f!s<$m!#4t+mQ3mO3e!x<-j!x<-jO1!s|%O2S3n!x<&n!s5%o!zm5!vl/!zy&>!#=k%9!uV,9!uV%9O1f7Q1Bf6f5O2S3pf5!u&%!#o7,3qO!#7-$!t@$r!yJ&sf8O2S3t!yJ$r!s3%u!w{3vO1S3w!u#$!#Ge'3!#Ge&3w!s|'Q3v!#35:!uC13sQ3r!t33xO1S3y!t3$x!t3+x!t3'y!t3,x!xz28!~q'!#Cc$QQ3cO1S3z!#Cq3Hf0!t,$!#qL'3!#qL%f0!t+%S3{O2Q3t!ti1!u<33sO1S3|!sq$s!vl%}!st$s!t{'|!su'~O2S40Q3!#s&00!w,$41!#F;4!u0$42!u05Q3|f0!u'+3~!tu3100Q!sw2!{}'3c!te'z!#4S%43O2S44!#4:$!#T=03}f0!uw5!t$+2!tY$zQ42O2S45!zt5!#6c/!zk$!#r:,:!zk%:O1f8Q1Bf7!|P$46f6!zk$47!zk,47O!#8:$1O2S4!#En$S49!sG'QQ49!sG/:f9!#;D$49f9!#;D10!#4Z-4:Q49!wS29!#3R24!wg&;!~9+4;Q4;O3e!sJ&3t!~S,tQ3tO3ei231bn0112301!zW%pB2123!wI$dQ43O2g00T^S4<Q3cf7Q43O3O!#JK$dO1S4=g00V=S4>!sE$O2O6!z'$!sB$?g00W_S4@!sB-!y614?Q4=!y7&d!vE&4?!#6M+d!v2:Q45Q44Q3c!v327O2O3e!|b-`O1S4A!|b<u!|b+uQ!|T%u!|TBrO1S4B!sc$r!x4%C!sf$r!u4'B!|T&4DO2S4E!#390!|T+F!|T23a!|L64B!|L+uQ4D!tm3!|L$F!|L9!$+'&4A!|L'GO2S4H!|L74Cf0!uo5!t$+!|L$4AQ3aO2S4I!|L>48!{P-8!{P/J!{P+8!{PBJQ48!{PDE!vc%K!{P,KQ4K!{P-u!{P,uQ3uO3e!{K<eQ4GO2Q4<Q3`f7Q4G!{F+eO1S4LQ4>!#?}%!{A&!s=$MQ4@!s=-!w~2MQ4L!x#&!#e[&4M!{<,e!{<<IQ4H!#?e0!{<,!u89!#<i8Q3oQ!#BE%n!#44%N!#H9'n!#H91000S4OO1S4PQ18Q4!#q,'4!#IO&4P!#>B&Q4!#q+1Q!#;s6Q3oQ4NQ3!$/_24QO1S4R!t4$Q!t4+Q!t4'R!t4,!#nR1!#Gg$!uyE3ZQ1!#TAH3>f2!#7f$S!#B4+4S!#T70YO2Q3Y!sM%T!s5%18Q4T!{;%U!#T7B4S!#8i,SO1!#Ig$O2S4V!#B#$4V!s5%W!ws&4V!ws&X!#T6&4V!#T61!ve$YO1S4Z!sh$Y!ve+Y!ve'Z!t6'Q4Y!ve1!x%;3ZQ4U!u@64WQ4XQ4V!tN3[O1S4\!tN$[!tN+[!tN'\!tN,[!tN?!#Se$e!#Z@13:!#4^$!$;`'4^!#3y=!#M+C3!te%BQ18!s?-!t#%_!xH%!#wd,4`!#M<6Q4_!sW%aO2Q4a!s\%bQ!s5$18Q4!$<=$4c!#M=B4!$<A,!t8$!s~%O2S4d!y#&dO1S4eO2S4f!y&'d!y&&gf7O2S4h!y,$d!s3%!#oW24jO1S4k!sq$j!w`+!#IF&4k!t@+Q4j!y1Hf0Q4c!y07fQ4gQ4d!tN3lO1S4m!tN$l!tN+l!tN'm!tN-l!y1@!#M@YQ3J!wd%n!xB-n!#MA6Q3!$Hc$4oO2Q4!$<K$4pQ!s5$18Q4pO!#MB&4q!#9]+qQ4q!#MB/4n!xA-nO1!s}&O2S4r!xA&!#>e%s!{+5!#MCU3p!{5,!s?,!u@%t!u;%u!t`-uO1Q4t!t`'!$;0$S4w!#<,$x!y`$v!s3%!#g<24zO1S4{!u8$z!x8+!$92&4{!s}+Q4z!#8`Ef0Q4wQ4!#N$1S4|O1S4}!t4$|!t4+|!t4'}!t4-!$9y1!#MV44gO1S4~!#Cr:4!#N]'4!#N]%f0!t,&S50O2Q4x!u>A4wO1S5!xB%w!vo$5!su%w!t}&5!w2'S53O2S54Q4w!u'5S55!#MX4!u2$56!#D2551!#D2&4xQ53!tv7!sw2!#Bl'g!ve'~!#4o&57O2S58!#D3652f0!t%10!t%/!#D3$~Q56O2S59!{25!#MYL46!{%,!s?,!tn%:!{%$5;!{%,5;O1Q5:!{%&5!#kC$S5!$,T'QQ5=!sH0>!#EA&5=!#EA3!#5-/5>Q5=!wf2!#EA354!wz%?!~b+5?Q5?!#EA+4x!~|,xQ4x!#EA=4hQ57!#EA$4gf7Q57!#EA&4hO1S5@Q4>!s@$!#EA&!s=%AQ4@!s=-!y52AQ5@!y6&!#\~&5A!#6e,h!{;;59Q58Q4g!#6w6!#MX,4dO1S5B!|d<y!|d+yQ!|U%y!|UBvO1S5C!sc$v!wy%D!sf$!#Z8&5C!|U+EO2S5F!#3=3!wY%G!|U24e!|M7C!|M+yQ5E!tn7!so2!|M+!#QF&5B!|M+HO2S5I!|M8Df0!t%10!t%/!|M$5BQ4eO2S5J!|M>5<!{@-<!{@0K!{@+<!{@BKQ5<!{@DF!ve%L!{@,LQ5L!{@-y!{@,yQ4y!{@?iQ5H!{@&df7Q5H!{@+iO1S5M!{@$d!{@-!s=$N!{@$d!{@:NQ5M!x%&!$1c&5N!{@-i!{@<JQ5I!#@&3!#M\V4sQ!#Bc%!#bW%5O!#M\&4r!#no55PO1S5QQ18Q5!$_I%=Q5P!u4'Q!#>\'Q5P!|4A!tN+5OQ4r!t53RO1S5S!t5$R!t5+R!t5'S!t5-!#o81!#M^J4!$3,1!#M^>Q3!#7\%T!#BR+5T!#M_/4]O2Q4!#mv$5U!s5%18Q5U!{?%V!#M_B5T!#8_,TO1!#JC%O2S5W!#BD$5!$`:$5X!ww&5!$`X%5Y!#M`&5W!#zp55ZO1S5[!sh$Z!vh+Z!vh'[!t7+Q5Z!sa1!x,;4^Q5V!uB65XQ5YQ5!#s,1S5\O1S5]!tO$\!tO+!#p]&5]!tO-\!tO?!#Mb%!{DE^Q!$+Q8g!$+J75^O1S5_!tm$^!tm+^!tm'_!$+J+5^!v>Dkf4!ts>8Q19Q32!#UY$Q4>!s2'6!sA&2~!sA,!s2&6Q2g!s5$1!s5'Zg00YAS5`Q!$PR$O6Q1IQ2]O1Q5`Q!$E&$O6Q2Fg00ZcS5a!sN-=Q2XQ2l!#4u$2Wf3Q2l!#4u$=Q2SQ2g!s@&Rf3Q2g!s@%>Q2!#Q^$g00\FS5b!t2$Q1A!sE+>Q2[O2Q5b!t8$Q2[!s@+KQ2G!s@&Jf3Q2G!s@+2!sy$!s@$1!st-?!st$I!t;$]eS5c!sy&I!sE'19!#~5%5dQ2<O2Q5cf4f3Q2<!sH'5dQ20!s?-0!#7N&5dO1S5eQ4>!si%!vW%!s<%fQ5`!s<,4!s<&gQ5a!s<,!yy/7Q5e!#<d&!#3F$5d!~y&5g!$Q,,5eO2Q5e!~t%h!uj%18Q5!#v`%!ss%!#Ur,!t/%!$V\/5eQ5f!#=2$iO2f0Q5!#8d-000S5j!sE%k!#VM%!#5'-!tf05ff2Q29Q5j!t_%l!#4|,lO!$\d-5kO2Q5!#v]$5m!s5%18Q5!$gI/!#4u7l!#4u,lO1Q!tk%O2S5!#vX%5n!sj%>Q5!#`F$Q5n!}I3oO1S5p!sT$o!}I+o!}I'p!s{+Q5o!}I?!#4o:37!{W$RQ2x!wL22G!vb12~!{$%30!um>32O1Q33!uK%3!{@&3!#7-3qO1S5r!uK$!$C0'5!#xU&5r!$:o'Q5!$C0M!z[$3e!z\%g00Q`S5sQ5df2f1f0O4Q19Q5sf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271t!s1$7i281s!s1$8o").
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
      assert (AB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit 0
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext []) t = false).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.lengthN].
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
    assert (AB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit 0
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext []) t = false).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.lengthN].
      destruct (t <? 32); [apply Z.testbit_0_l|]. cbv zeta.
      replace ((Z.to_N ((t - 32) / 8) <? 0)%N) with false; [reflexivity|]. symmetry. apply N.ltb_ge. lia. }
    rewrite AB. reflexivity. }
  pose proof (EALL gg) as E. rewrite HA in E. revert E.
  destruct (HB.lv_fin flush wh (HB.lv_so flush wh a)) as [sx zx]. intros E. cbn [fst].
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

(** ** the granted states' block ids and head; the socket's twin is the grant with other window bytes *)
Lemma uw_blksW : forall s b g src e cp,
  is_self_blk (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = is_self_blk s
  /\ is_window_blk (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = Some b
  /\ is_head (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = is_head s
  /\ is_wbits (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = is_wbits s.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_infwWGm ()) [] "#%_Lp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g00_ES11g001VS12Q12pB1000g0024Q!s7$g00A3S13g006]S14g00`WS15f5f4f3O3S16O1g00?ZS17O2S18g005`S19Q19g00b6S1:g005FS1;Q!t:$bQS1<Q19Q!tP$6@S1=Q14!s7%f0g009]S1>g00;>S1?g00d3S1@Q15f7f6f5O3S1Ag00eTS1Bg00fjS1Cg00gHS1D!tZ$gmS1EQ1AO1O2O2Q17!s'&S1FQ1An010!s#$2!u}%GO1S1Hf!sP$>Q!t?$<_S1IQ1Gg00>AS1J!u~%3fS1KQ!sV%LQ17f4g00@8S1Mf3Q1HO2Q1HO6O2S1N!tB&4Q1NO1O2!uc+@US1OQ!vl$APS1PQ1Mf!sD%2g00BgS1Qf2Q!s>$Q1Hg00CDS1R!tB&SO2O1S1TO2f2Q1T!u>01S1U!sE%V!tJ$O1!uC%Q1I!s%$GQ!u<$Q1LQ1Sf4Q1Mf3f2O2S1WQ1U!u+%X!sJ'KQ1XO1!uX$!sO$Q1VO2Q1V!sM%Y!s5&4Q1Y!uS,Q1Qg00DcS1Z!s7'3Q1R!tQ$XQ1Pg00FBS1[!s:$!t+$!t~$O2S1\O1!st$\!st%?Q1\!v^&\!uZ-101S1]O1S1^!sT$]!sT%>Q1]!vO$[Q1^!s{+Q1]!sa1!s4?S1_O1Q1<f7O1O3Q1:Q1;g00iLS1`Q11!yi$inS1aQ1_!s3$kRS1bQ11f!v-$c!sZ'!x3%l4S1d!sP$Q1d!sy';!vv$E!s=&E!s=%O2O2O2f0Q!{f&!wv%!{O$6f5f4O3S1eQ1BQ1CQ1D!s_$Q1e!{;5fO1S1gf!vj$h!wC$9!t_'1Q!|x'f0!y#-!t8-8f7f6O3S1i!t83i!t85j!y8-jO1S1kQ17f5Q1Mf4!u9$!s;$lO2Q1l!yC%m!{p,m!yC/O!y5$P!yu&9!s{$Qf!s9&Q1l!y=$!st$n!{=%oO2f3Q1o!}t3p!sE%q!{\8!t~+kQ1n!tv&f3O2S1rQ1p!tp%s!uJ-s!{\%!uG'qO2Q1q!sM%t!s5&4Q1t!{\0Q!{W6s!zP'R!sz&p!{R'u!{R&u!{R+u!v@&u!zS3vO1S1w!sT$v!{R+v!t$'w!s{+Q1v!{ROx!{R%8!{R,Q!{M&Q1aQ!sE%!{C$!x`$y!{C-Q1d!sF&d!se'!{>+!s=$E!s=%!{>'g00mRS1z!zH-!wc+F!w<-FO1S1{!#3u-4!s;&|O2Q1|!wG%}!y`,}!vj%~!}l-S20!uC6!sH$cO3S21!u<1~!}T-S22!u?-~!}W-S23O2S24O2S25g00F_S26!uA%!sG$2S27Q1zQ21Q24Q26!tJ,cO2S28!sB$2Q23!sB$2!t@'2S29!s8'E!s8':O4O4O4Q1:Q20Q25O2eQ!#8[-|!yc$FO1S2;!{Y$2<O2S2=!~N;!|q0!#<K$2f0f4!sv'!#3v09f8f7O3S2>!~d22>!~d42?O1Q1RQ2?O1S2@!t[%!#<D22B!s>%C!}N72?!xl,!sl%DQ2@f6Q1Mf5f!w5$EQ2B!xf$2!y@-2FO!}V$!sO%Q2CO2Q2C!sM%G!s5%14Q2G!}VC2F!}V,!sz$!t|%O2S2H!}V%2H!}V'2H!uq%2H!|W22IO1S2J!sT$I!}V'2I!t$&2J!s{+Q2I!}H@2K!{-%9!}H9!sE%!}H$8O2S2L!}H2!sF%d!se'!{/'!s=%E!s=%!#9`+!#6v-f3!wj%M!wj&S2N!#94G!#970:f9f8O3S2O!yQ3O!yQ5P!x;-PO1S2Q!wJ$!s1$Rf7Q1Mf6f5O2S2Sf5!xG%T!sY-T!xn%!sN%!u=&5f5!u3%UO2S2VQ2!#@\$2WQ2U!y#&W!y#DT!y#-TO1!sy%O2S2X!x~&XO1S2Y!y%&X!uD&ZQ2X!x;3[O1S2\!sZ$[!y++[!y+'\!t$'Q2[!y'A]!y'%:!y':]!y'+9O2S2^!y'3!sF$d!se'!y'+!s=$E!s=%!y',!#7H7!}]-!}U'2Ef4!v{%_!w[-_!}K0!#3w%f4!w[%`O2S2aQ2`!s^%bQ2`!w[&b!w#%c!{c-S2d!ua6cO1Q2LO3S2e!uZ1c!{_-S2f!u]-c!{b-S2gO2S2hO2S2iQ!#7f'9!tM%jQ1zQ2eQ2h!#7f-2LO2S2k!sB$fQ2g!#7f+!s]&l!#7f+!s8&m!#7f,dQ2iO2e!yv-_!yv-_O1!v<%O2S2n!yv&n!s5%o!#7u<!zv,f0!wj$!#CQ3;f:f9O3S2p!}@3p!}@5q!x0-qO1S2r!tk$!s1$sf8Q1Mf7f!wz$tf6!x'%u!u;-uO1f6!u;'v!sz&wQ2!#?q1S2xO1S2y!uZ$x!{v+x!{v'y!sk'Q2x!s`3z!y0%;!{h:z!{h+:O2S2{!{h3!sF$d!se'!y1+!s=$E!s=%!{h,!v{$2ZO1S2|!tz$Z!uP%}!#5gD!wM4<f;f:O3S2~!wM3~!wM430!wM,30O1S31Q1R!s1&2f9Q1Mf8f!sP$3f7!wM$34!wM,34O1f7!wM&35!sz&6!sG'ZQ36!sG,Q36!w%237!w%%<!w%9!sE%!w%$;O2S38!w%2!sF%d!se'!w%'!s=%E!s=%!#3k:2w!ts,2w!yc-39!xe-S3:!te69O1Q2{O3S3;!t^19!xa-S3<!ta-9!xd-S3=O2S3>O2S3?!~o,;!tM%@Q1zQ3;Q3>!~o0{O2S3A!sB$<Q3=!~o,!s]&B!~o,!s8&C!~o,3:Q3?!~o$!u{-2w!u_0D!{I6w!u_+E!{B1w!u_0F!{E-w!u_0GO2S3HO2S3IQ!uP&EQ3HQ!u@&FQ3GQ3BQ!tz0DQ3IO2ei201bn0112001!yF%i212b0pB21!#Gu+!#4P,2}!xG$Z!~:'|!#;2+Z!z73JO!#:|>!sE$!#:r3!s[%!#:r3!s=%!#:r/e!~/'XO1S3KQ2YO2S3L!~&A35!|E-5!|E/5!u43MO!|E@MO1Q!|;5M!|;9M!|;Gv!|;-v!|;/N!yZ0O!t[6N!yZ+P!t^1N!yZ0Q!ta-N!yZ0RO2S3SO2S3T!yZ'PQ3S!yZ'QQ3R!yZ4OQ3T!{V4v!tz0U!{V6v!tz+V!{V1v!tz0W!{V-v!tz0XO2S3!x[$Z!tz'VQ3Y!tz'WQ3X!tz4UQ3ZO2e!{Q1!{K<3L!wW$X!wW&3K!{K,!#D923[!{KA[!{K8[!{K9[!{K5!u$J!#Fo-2oQ1?Q2n!#LA%n!u$3\O1S3]Q14Q3!#_s%>Q3\!ub']!#@E&Q3!#`#23^!ub%!#L29!sE$!#L$3!s[%!#L$3!s=%!#L$/!ubK2NQ!#[F@rf3!#<3$!#F?,3!#F?%!#[<%2MO2S3`Q2M!sP%a!s8$!v2$aO!#JfA3!#Cn,3_O1!#Mx$O2S3bO1!si$b!si%?Q3b!wK%3b!vi3cO1S3d!sT$c!wK+c!wK'd!sz'Q3c!#J`?3e!wY%!#[/9!sE%!#Z}2!s<%!#Z}3!s=%!#Z}/e!#`R2oO2O1S3f!#P[&3g!#ArD!#K,$!#O{&2QQ2Rf7Q2S!s|%Q14Q2PO1Q2R!sx%h!wX%i!x&-iO!#Ox5Q3h!sW%jO2Q3j!s\%kQ!s5$14Q3k!x6Di!x6-iO1!sw&O2S3l!x7&lO1S3m!x:&l!#BX%nQ3l!wM3oO1S3p!sZ$o!x=+o!x='p!t%+Q3o!x>AqO!#3U?q!#3U7!s[$!#3U4!s=$!#On]Q2A!vt%r!wR-rO!#Oo5Q2A!wR%sO2Q3s!s\%tQ!s5$14Q3t!vu%uO!#3F+S3v!uV6u!#Om&3w!uY1!sa$!#Om&3x!u\-!s@$!#Om&3yO2S3zO2S3{Q!#O^$3wQ3zQ!#ON$3xQ3yQ2lQ!#O0-3vQ3{!#O0/3r!y0-rO1!uU&O2S3|!y0&|!s5%!#JY;!#O1:!#NQ'2rQ2sf8Q2t!{n-!xM$s!vi%~!vd$40!tY,40O1Q3~!tY&41!zN%42Q4!y]343O1S44Q14Q43!zN'4!}~%[Q44!sl+Q43!sa35O1!#NP=!sE$!#NF3!s[%!#NF3!s=%!#NF83nO1S46!vk$!#Rv$47!#3RD!vb$!#Mf'31Q32f9Q3!#mi'4Q3!vC$2!vb$48!vb%9!vb-9O1Q48!vb':!vb&;!sH'ZQ4;!sH-Q4;!v>3<!v>%!#DF9!sE$!#DF3!s[%!#DF3!s=%!#DFA42!tj-2!xp0=!wq-S4>!t\6=!#BK&4?!t_1=!ww-S4@!tb-=!wz-S4AO2S4BO2S4C!#BK%4?Q4B!#BK%4@Q4A!#BK24>Q4C!#DG2!u0$!tz,!#Lw5!sH$!tz%!#Lw0!sa%!tz+!#Lw,!s@%!tz+GO2S4HO2S4!#Lw&4EQ4!#Lw&4FQ4!#Lw34DQ4I!#?aL47Q1>Q3n!|W'6!#8#,!#BF24!#Lm@4!#Lm74!#Lm84!#Lm<3lO1S4KQ3mO2S4!#LmA4:!yb-:!{N0:!u53!#Ln@4!#Ln74!#Ln84!#LnF41!tj-1!{N0!#Lo/4!#Lo54!#Lo'4!#Lo04!#Lo/4!#Lo,4!#Lo/4RO2S4SO2S4!#Lo&4PQ4!#Lo&4QQ4!#Lo34OQ4!#Lo3!u0$!tz,!#Lo5!sH$!tz%!#Lo0!sa%!tz+!#Lo,!s@%!tz+XO2S4YO2S4!#Lo&4VQ4!#Lo&4WQ4!#Lo34UQ4!#LoM4L!{N$l!{N'K!{N-!#A224!#Lp@4!#Lp74!#Lp84!#Lph3}Q1?Q3|!#HK%|!u$3\O1S4]Q14Q4!#Lp'4!#Lp&4]!#>,'Q4!#Lq24!#Lq@4!#Lq74!#Lq84!#Lq\3g!#LqBQ1o!#;B$!#Lr,4!#Lr03fO2Q3f!sM%`!s5%14Q4`O!#G_A4!#Lo,!sz%o!}`'aO1!sj$!#M[%?Q4a!wK%4a!vh3bO1S4c!sT$b!wK+b!wK'c!s{+Q4b!#GY?4d!wY%!#Lq9!sE%!#Lq2!s<%!#Lq3!s=%!#Lq0!z>K!#M?,!$7S%Q2=f2Q2<!u#-000S4e!#@'$!#M[&!x91!#{P'{Q2;f4Q1WQ4e!wj%g!x9-gO!$6y-4fO2Q4!x9&h!s5%14Q4h!x9Dg!x9-gO1Q!tk%O2S4i!x9&i!x9+i!x9&i!wH3jO1S4k!sT$j!x9+j!x9'k!s{+Q4j!x9Al!x9%7!x9:!sE$c!x93!s<$!$6C3!s=%!$6C/!x9Lh!wY-f!w;,1fO1S4mQ17f3!xU&gO!s'$!w>$!#Yg%14Q4n!w>/!y/-1!y/&1Qf1!#F1&g!wQ$!t%$!#Sd$4pO2f1Q4p!yN3q!sE%r!yN8!tv'4mQ4o!tn&f!x7$sQ4!$4M$4t!yW-t!yW%!u?&4rO!s'$!sM$u!s5%14Q4u!yWDt!yW-tO1Q!tt%O2S4v!yW&v!yW+!#sI$Q4!#sF24wO1S4x!sT$w!yW+!#mS&4x!s{+Q4w!yW?!s}3y!ye%6!ye:!sE$bQ11f5O2S4z!yo3!sF$d!se'!yo+!s=$E!s=%!#Bj'!$=3$eO1S4{!w=%|!vI$!#XhB!#X5,1iO1S4}!$;s1!s;$~O2Q4!#Ow$50!y}+50!y}:!$;s54~!ww$iO1S51!y^$52O2f3Q52!y}253!sE%4!y}8!t~'4}Q51!#9`$5!#_T$55!uA,55O!#9`-54O2Q5!$#<$56!s5%14Q56!ytC5!#ku'R!sz%5!#_R&57!yt%57!yt'57!v7%57!xu258O1S59!sT$8!yt'58!t$&59!s{+Q58!ytN5:O!#9n>!sE%!#9n2!s<%!#9n3!s=%!$;`1!#ZI9A!yH-AO1S5;!$;[1!s;$<O2Q5<!w8%=!yH,=!v[%>O!#6f+S5?!u46!sH$cO3S5@!u71!s?$!$;[&5A!u:-!s@$!$;[&5BO2S5CO2S5DQ!$;G$5@Q5CQ!$;7$5AQ5BQ29Q!$:q-5?Q5D!$:q15<!xy$!uJ$E!zW%FO2S5G!|l;!$:qD2!tw$R!s-$S5H!s{%I!{l3J!s>%K!{l72>!wJ,!sl%LQ5H!#^r$5J!w;%M!{t-MO!#^r-5KO2Q5K!sM%N!s5%14Q5N!{tDM!{t-MO1Q!ts%O2S5O!{t&O!{t+O!{t&O!zu3PO1S5Q!sT$P!{t+P!{t'Q!s{+Q5P!{fARO!#G1>!sE$!#G13!s[%!#G13!s=%!$9~2!$9`K2O!wV-OO1S5S!xO$!s1$Tf7Q!$8w'5U!w]-U!w]%7Q!$8_+5V!$8_'5V!wVDU!wV-U!$8_,5W!wU&WO1S5X!wX&W!#\Z$5YQ5W!vj3ZO1S5[!sZ$Z!w[+!#|S&5[!#t-'5Z!wZA\O!#NJ>!sE$!#NJ3!s[%!#NJ3!s=%!#geK!{y'!{q,!$8U%5]!w9-]!{p'!$8=+5^!$8='5^!v]%_!yp-S5`!u?6_!#gN&5a!uB1_!yv-S5b!uE-_!yy-S5cO2S5dO2S5e!#gN%5aQ5d!#gN%5bQ5c!#gN25`Q5e!#gN/5]!xo-]!$7X,5f!xo&f!s5%!#p4;!#gM;p!{8-pO1S5h!{8$!s1$if8Q!$6o'5j!tR-j!#~u,5k!z-&lQ5k!y>3mO1S5n!tq$m!z-+m!z-'n!$6o'5m!s`3o!wb%!#gE9!sE$!#gE3!s[%!#gE3!s=%!#gE85YO1S5p!tp$Y!uF%q!~lE!vZ%~!vZ-~O1S5!$:T$!s1$sf9Q!$5|'5!#F;,5t!$5|,5!$Sv$S5!$&r,5v!$+],5!#FA25!$1_%!#^m9!sE$!#^m3!s[%!#^m3!s=%!#^mA5l!ti-l!xf/x!wh-S5y!t[6x!#\p&5z!t^1x!wn-S5{!ta-x!wq-S5|O2S5}O2S5~!#\p%5zQ5}!#\p%5{Q5|!#\p25yQ5~!#^l25l!tz/6!$TL5!sH$!tz$6!$TL0!sa%!tz'6!$TL,!s@%!tz'63O2S64O2S65!tz&61Q64!tz&62Q63!tz360Q65!#P>L5q!wW$Y!|M'p!#7U+Y!y=266O!#7G>!sE$!#7G3!s[%!#7G3!s=%!#g;75WO1S67Q5XO2S68!|GA5u!y`-u!{K/!$\\269!{K@!sE$!{K4!s[%!{K4!s=%!{KCk!ti-k!{K-6:!yO0;!t[6:!yO+<!t^1:!yO0=!ta-:!yO0>O2S6?O2S6@!yO'<Q6?!yO'=Q6>!yO4;Q6@!{K4k!tz0A!{K6k!tz+B!{K1k!tz0C!{K-k!tz0DO2S6EO2S6F!tz'BQ6E!tz'CQ6D!tz4AQ6F!{KM68!wW$W!wW&67!{K,!#@\26G!{KAG!{K8G!{K9G!{K5!#g8U5gQ1?Q5!#_Y$Q5f!u$3HO1S6IQ14Q6!$Zs%>Q6H!ub'I!$5&'6!$[#26!#rD%!#G+9!sE$!#G+3!s[%!#G+3!s=%!$5&g!#TU4!$5&%6K!#;c+6KO!#TT%!$4x+6L!$4x'6LO!#G#A6K!#<-+6K!$4x,6MO1!si$M!si%?Q6!$\-$Q6M!v_3NO1S6O!sT$N!wA+N!wA'O!$4x'6N!#Fy?6P!wO%!#T=9!sE%!#T=2!s<%!#T=3!s=%!$4x?52O2O1S6Q!#P-%S6R!#@,D!#Ks05SQ!#Kc%!s|%Q14Q2OO1Q5T!sx%S!wX%!$]r,6!$]r7Q6!$xC$6UO2Q6!#L7$6VQ6!#L7%6!#L7C6!$]p,!t1$!sw%O2S6!#L8%6WO1S6!#L8%6!#L8%6YQ6!~Z4ZO1S6[!sZ$!#L8'6!#L8&6[!t%+Q6!#L9@6!#L9@6!#L976!#L986!#L9bQ5I!vt%!#L:,6!#L:'!$4x/5I!wR%^O2Q6^!s\%_Q!s5$14Q6_!vu%`O!#3<+S6a!uV6`!#LP&6b!uY1!sa$!#LP&6c!u\-!s@$!#LP&6dO2S6eO2S6f!#LP%6bQ6e!#LP%6cQ6d!#LP26aQ6f!#LP/6!#LP,!ug$!uU%O2S6g!y0&g!s5%!$yJ;!#LQC5hQ!#LA%!{n-pO1Q5i!vi%i!vd%!#LW,6jO1Q6i!tY'!#LX%6lQ6!#LX26mO1S6n!tx$!#LX'6!#LX&6n!sl+Q6!#LY26!#LY@6!#LY76!#LY86!#LY=6YO1S6p!tq$!#LY$6!#LYS5rQ!#LI%!vb-~O1Q5!$8\$6!#lI$6!$yj,6sO1Q6r!vb't!vb&!#D;,6u!sH-Q6!#D<3!$Nj%!#D<:v!#D<7!$Nd%!#D<2!$Na%!#D<?6!#La,6l!xp0!$Xu/6x!t\6!$Xu'6y!t_1!$Xu/6z!tb-!$Xu/6{O2S6|O2S6}!#BA&yQ6|!#BA&zQ6{!#BA3xQ6}!#D=26!#Lb0~!tz6!#Lb'70!tz1!#Lb/71!tz-!#Lb/72O2S73O2S74!tz&70Q73!tz&71Q72!tz4~Q74!#D=Mq!wX$!#Lb&6p!#8#,!#Lc27!$>Q%!#7q9!sE$!#7q3!s[%!#7q3!s=%!#Lc76WO1S76Q6XO2S7!$>KA6t!yb-t!{N0t!u538!{N@!sE$!{N4!s[%!{N4!s=%!{NC!#Ld,6k!{N/7!$c~/7!$c~57!$c~'7!$c~07!$c~/7!$c~,7!$c~/7=O2S7>O2S7?!yR';Q7>!yR'<Q7=!yR37:Q7!$cA36!#Le/7@!{N6!#Le'7A!{N1!#Le/7B!{N-!#Le/7CO2S7DO2S7E!tz'AQ7D!tz'BQ7C!tz4@Q7E!{NM77!wX$!#Le&76!{N-!#A227F!{NAF!{N8F!{N9FO!#Lff6hQ1?Q6g!#HK%g!u$3GO1S7HQ14Q7!%%G%>Q7G!uc'H!#>,'Q7G!sa3I!uc%!#Lg9!sE$!#Lg3!s[%!#Lg3!s=%!#LgW6R!#LgBQ52O6O2S7J!#CB+7JO!#z>-6QO2Q6Q!sM%K!s5%14Q7KO!#G_A7J!#<>+!sz$!#J5$O2S7LO1!sj$!#M[%?Q7L!wK%7L!vh3MO1S7N!sT$M!wK+!#rJ&7N!s{+Q7M!#GY?7O!wY%!#Lq9!sE%!#Lq2!s<%!#Lq3!s=%!$4xk5Gf2Q5F!u#-000S7PO2O1S7Q!$#Q7!#{/&5;Q5E!$4x$7P!wj%R!x9-RO!$4x-7QO2Q7!x9&S!s5%14Q7S!x9DR!x9-RO1Q!tk%O2S7T!x9&T!x9+T!x9&T!wH3UO1S7V!sT$U!x9+!#s,&7V!s{+Q7U!x9AW!x9%!$4x9!sE%!$4x2!s<%!$4x3!s=%!$4xW4|!wY-e!w;,1eO1S7X!$2_-{O!s'$!w>$Y!$#W'7!%I3/!$4x@4{!wQ$!t%$Z!y/%[O2f1Q7[!yN3\!sE%]!yN8!tv'7XQ7Zf3Q4sQ7\!tg%^!yN-^O!$4o-7]O!s'$!sM$_!s5%14Q7_!yND^!yN-^O1Q!tk%O2S7`!yN&`!yN+`!yN&`!x]3aO1S7b!sT$a!yN+a!yN'b!s{+Q7a!yN?!s}3!%/^%!$4o9!sE$!$4e3!s[%!$4e3!s=%!$4e0!~oK!%T$+Q18!ws'@Q16!%J+26O!%%21Q16!xj3dO1S7ef0!vC%!xe%7d!xG-!sG$fQ17f2!z$%7eO2Q7!$A;$7g!zZ,g!zZ:0!zZ,!$^|$MQ7e!xN$!t%$!$g]$7iO2f0Q7!$@[-001S7j!sE%k!zZ7!tv+7fQ7h!tn&!uA$7!$hO$7l!u?-l!z`%!u<'kO2Q7k!sM%m!s5%14Q7m!z`Dl!z`-lO1Q!tq%O2S7!%2w%7n!z`+!$?k%7!$W427oO1S7p!sT$!$hp'7!$hp&7p!s{+Q7o!z`O!$h~%5!z`:!sE$bQ11f4O2S7r!zj3!$i0%5!zj2!$i0%5!zj-!zV/g00mmQ16f2!wD$4S7s!tUAsO1Q!tK5s!tK9s!tK5i222cppB0122i231e!s1$3i243src!s3$4i251g!s1$5!s+$0i261s!s1$6o").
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
  is_window_blk s = Some bw -> W <> 0 -> W mod 16 = 0 -> AddrAU.img_hi <= W -> W + arr_len (is_window s) <= 2 ^ 47 ->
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
