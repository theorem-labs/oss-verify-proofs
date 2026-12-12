(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (Part D, SEQ_INFL16,          ,           ): inflate's SEQ congruence on a CAR state, for the same call and
   the same window grant, data_type included: the DU lift's named model premise SEQ_INFL16 (      's infl_R_core, first
   premise), stated with exactly its text at ivar_16 and proved at any variant with the auxiliary fields (iv_aux).
   InflateIeqHarness.inflate_cong2 (ivar_ref, from UI) is the template; what differs:
   - CAR gives only the carrier invariant UIc of the head-erased state: the loop runs under InflateInvC.pinvc on the
     padded entry record (InfcCall.entryc), by InflateIeqLoopC.I_loopc, and InflatePad.inf_loop_pad takes both runs
     back to the plain records; the head comes back by InflatePHead.inflate_p_head;
   - the window grant is a value (any one is some oracle's), so InflateIeqHarness.inf_leave_cong2 gives the leave;
   - data_type: the leave writes it from bits / last / mode, which SEQ keeps; on the other paths it is the call's own,
     which the loop keeps (InflateIeqFrame.inf_loop_dt) *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState InflateArms Inflate InflateInv InflateInvW InflateInvC InflateInvCall InflateInvApi
  InflateIeq InflateIeqApi HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateCall InflatePHead InflatePad InflateTin InfcCall
  InflateIeqHarness InflateIeqFrame InflateIeqLoopC.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflateIeq16 () := KReplay.lz_vm "##BjI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00C!t4k6ZIface3arrI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and!sA:2eq!tun!v'07is_bits!t+mHarnessFacts7uw_core!u2}last!t+}mode!wX29Datatypes6option!w`n4Prog3blk!{_y7codeptr00C56Stdlib6ZArith6BinInt1Z3leb!vmy8is_wsiz!vn=4bool!tj?eqbK!~p~!~p+1K!}t?1!v>y:iset_whave!t/~_wnext!t/~!xR%!#6Qr5shl32!w]@!sD>8positive03!{B~!#6Dp!t,/;!vw%indow!vxs8arr_bli!y&z9is!u/'!~5<subC!~r<negb!ujs6wrap32!#5[=t!#5[~!}8}!t,$have!uQ=addK!#?d;1K!#?d:1".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** ** the head pointer: SEQ is blind to a common change of it *)
Lemma iset_head_eta : forall s, iset_head s (is_head s) = s.        Proof. intros []. reflexivity. Qed.
Lemma iset_head_head : forall s h h', iset_head (iset_head s h) h' = iset_head s h'. Proof. intros [] h h'. reflexivity. Qed.

Lemma SEQ_sethead : forall a1 a2 h, SEQ a1 a2 -> SEQ (iset_head a1 h) (iset_head a2 h).
Proof.
  intros a1 a2 h (C & R). split; [| exact R].
  unfold icoreq in *. destruct a1, a2. cbn in *. injection C. intros. congruence.
Qed.
Lemma SEQ_unhead : forall a1 a2 h, is_head a2 = is_head a1 -> SEQ (iset_head a1 h) (iset_head a2 h) -> SEQ a1 a2.
Proof.
  intros a1 a2 h Eh S. pose proof (SEQ_sethead _ _ (is_head a1) S) as S'.
  rewrite !iset_head_head, iset_head_eta, <- Eh, iset_head_eta in S'. exact S'.
Qed.

(** inflate_p keeps the head pointer *)
Lemma inflate_p_keephead : forall iv ans s zc fl, is_head (fst (fst (inflate_p iv ans s zc fl))) = is_head s.
Proof.
  intros iv ans s zc fl. pose proof (InflatePHead.inflate_p_head iv ans s zc fl (is_head s)) as E.
  rewrite iset_head_eta in E. destruct (inflate_p iv ans s zc fl) as [[s' z] a]. cbn [fst].
  apply (f_equal (fun p => is_head (fst (fst p)))) in E. cbn [fst] in E. rewrite E. reflexivity.
Qed.

(** ** the leave, at two window grants of the same block (their garbage may differ: InflateIeqHarness.AQ) *)
Lemma cdt_self : forall c, cdt c (ic_data_type c) = c.     Proof. intros []. reflexivity. Qed.
Lemma AQ_refl : forall ans, InflateIeqHarness.AQ ans ans.  Proof. intros [[b g]|]; cbn; [reflexivity | exact I]. Qed.

(** two such grants are two oracles' grants at one count, the oracles failing alike *)
Lemma ans_hans2 : forall ans1 ans2 : option (blk * (Z -> Z)), InflateIeqHarness.AQ ans1 ans2 ->
  exists o1 o2 n, InflateIeqHarness.hq o1 o2 /\ ans1 = hans o1 n /\ ans2 = hans o2 n.
Proof.
  intros [[b1 g1]|] [[b2 g2]|] A; cbn in A; try contradiction.
  - subst b2. exists (mkHO (fun _ => false) (fun _ => g1) (fun _ => zstrm0)), (mkHO (fun _ => false) (fun _ => g2) (fun _ => zstrm0)),
      (Z.of_N b1). split; [intros k; reflexivity|]. unfold hans, hgrant. cbn [ho_fail ho_garb]. rewrite N2Z.id. split; reflexivity.
  - exists (mkHO (fun _ => true) (fun _ _ => 0) (fun _ => zstrm0)), (mkHO (fun _ => true) (fun _ _ => 0) (fun _ => zstrm0)), 0.
    split; [intros k; reflexivity|]. split; reflexivity.
Qed.

Lemma leave_p_cong : forall ans1 ans2 flush s1 s2 c r, InflateIeqHarness.AQ ans1 ans2 -> SEQX (chk_guard s1 r) s1 s2 ->
  snd (inf_leave_p ans2 flush (mkW s2 c r)) = snd (inf_leave_p ans1 flush (mkW s1 c r))
  /\ RZS (fst (inf_leave_p ans1 flush (mkW s1 c r))) (fst (inf_leave_p ans2 flush (mkW s2 c r))).
Proof.
  intros ans1 ans2 flush s1 s2 c r A SQ. destruct (ans_hans2 ans1 ans2 A) as (o1 & o2 & n & HQ & -> & ->).
  destruct (InflateIeqHarness.inf_leave_cong2 flush s1 s2 c (ic_data_type c) r SQ o1 o2 n [] false HQ)
    as (a & b & n' & log' & bad' & E1 & E2 & R).
  rewrite inf_leave_hz in E1, E2. rewrite cdt_self in E2.
  destruct (inf_leave_p (hans o1 n) flush (mkW s1 c r)) as [p1 a1].
  destruct (inf_leave_p (hans o2 n) flush (mkW s2 c r)) as [p2 a2].
  cbn [fst snd]. unfold hstep in E1, E2. rewrite (InflateIeqHarness.hq_hgrant o1 o2 n HQ) in E2.
  destruct a1 as [z1|], a2 as [z2|]; injection E1; injection E2; intros; subst; split; try exact R; try reflexivity.
  - congruence.
  - exfalso. lia.
  - exfalso. lia.
Qed.

(** the leave's data_type: from bits / last / mode after the window update, or the call's own on the MEM path *)
Lemma uw_core_dtv : forall s src e cp,
  is_bits (uw_core s src e cp) = is_bits s /\ is_last (uw_core s src e cp) = is_last s /\ is_mode (uw_core s src e cp) = is_mode s.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateIeq16 ()) [] "#$Rip%1p%2p%3p%4p'2g0000S10Q10g001VS11g002jS12Q12g003HS13g003cS14!s9%4=S15g005[S16f3f2f1f0O4S17O1Q15f3O1O3Q13Q!sW'79S18Q!sE%8!sE'!sB&8WS19!sB&9!sB%O2O2i202cppB1120i211e!s1$1i223src!s3$2f0Q!tt$!s%F1g00:5g00:WS1:O1!sG2g00;iS1;Q1;!sg;!s%'!s8+:!sA-!sj&=Ig00=fS1<g00?ES1=!vu%?eS1>Q!s<$@BS1?fXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3OVS1@O1g00AhS1AO2g00BFS1Bg00CgS1Cg00EHS1DQ1@g00FiS1Eg00H?S1Fg00H]S1G!se$IBS1HQ1@O1O2O2Q1A!s'+@n010!s#$20100S1IO1S1Jf0O2S1KQ1=!s%$!xA&Q15!s5$0f0Q1BQ!tN$JaS1L!s<%Q!v#$Q1?fZfY!u~kOVS1MO1S1N!u$$S1O!tI%Q1DQ1MQ1EQ1FQ1GO1Q1HQ1M!uX3S1PQ1M!u[3Qg00LCS1R!xJ%M\S1SQ1QO1S1TQ1Af4g00O<S1Uf3!uH$!s@$VO2Q1VO6O2S1W!t0&<Q1WO1O2Q!x}'OYS1XQ1>g00P7S1YQ1Uf!sD%2g00QNS1Zf2Q!s>$Q1Vg00QkS1[!t0&\O2O1S1]O2f2Q1]!u+-001S1^!sE%_!tJ$O1!u~'L!s%$QQ!uD$Q1TQ1\f4Q1Uf3f!v%$^!u%%`!sG'SQ1`O1!u]$!sL$Q1_O2Q1_!sM%a!s5&<Q1a!uP,Q1Zg00SJS1b!xZ-[!tN$`Q1Yg00TiS1c!s:$!t+$!t{$O2S1dO1!st$d!st%CQ1d!v[&d!w]01S1eO1S1f!sT$e!sc%g!u[$e!vO$cQ1f!s~+Q1e!sd1!s4?S1hO1!z{$!y`$i!#4p,Q18Q!sD%8!sD&j!#4o&Q19!sA&9!sA&k!#4n$f!{P-!{Nlf4OVS1l!w_$O2S1m!}27!x_+!};/!{p$?f[!}+mOVS1n!|i3n!|i5oQ1n!|i3p!y}-p!y}%5Q1Uf4!vO$pO1S1qO2Q1q!z,%r!|W,r!xa%s!wq&nO1S1t!wq3s!wq&!sD$u!wq0s!wq&!sA$v!wq'g00UFS1w!vd7P!tz-P!{y1<!s8$S1xO2Q1x!tz%y!tz,y!tz%zO1Q!ye5!s<$jO3S1{!tm-!s<$kO3S1|O2g00UaS1}!sC$iO2S1~Q1wQ1{Q1|Q!s=&jO2S20!s4'kO2S21O4O4Q!uC9M!uC-M!uC1NO2Q1N!u;$2!x/'<Q2!}W%23!u;7!s<%jO3S24!u;,!s<%kO3S25O2Q!u'%24Q25Q20Q!tm%i231bn0112301!}6%pB2123Q1X!|F$YQ1Uf1!#5j$Q1Zf1!#5e&<!#3a&m!{?-l!zF3l!#:c4l!zC226O1Q1[Q26!sR$1S27O2f1Q27!#6Q0!#6D$!#6K%!#;0@!#6e&!#;--nO1S28!tR&!{r629!wY,29!ta&9O1S2:!{z&f3O2!v#,3!v#,!sU$2:!u3%;O2f3Q2;!#8^12<!x@%=!t4-=O!}$0!w1$3Q2<!so%>O2Q2>!s\%?Q!s5$1<Q2?!#86/Q!#8142=!#7#&[!t1%!sw%O2S2@O1!sj$@!s5%A!sU$@!v2%2!#?C01S2BO1S2C!sW$B!tC%BQ2B!t'&2C!s~+Q2B!#7v?2DO1Q!~{4!s<%!~s0!s9%!~k+Q1O!#6U?!#6X8\!#6ZlOVS2E!{822E!#6X32FQ2E!yd3G!xV-G!yd&GO1S2Hf6Q1Uf5f4O2S2I!yg,4!yg-GO1Q2H!xv%JO2f4Q2J!yg3K!y1%L!t7-L!yg%!t/%!yg&4Q2K!so%MO2Q2M!s\%NQ!s5$1<Q2N!x{%OO1Q15!uV$S2P!ws3!sD$8!sD&Q!w{0!sA$9!sA&R!x',!|101o!uz%1o!~C%!{%&!xI>!xA-]!xCmOVS2S!xA3S!xA5T!vt-T!x,&TO1S2Uf7Q1Uf6f5O2S2V!x,%f0!w5'!vp$TO1Q2U!w;%W!w}3X!wG%Y!t/-Y!w}%!t#%!w}&5Q2X!sh%ZO2Q2Z!s\%[Q!s5$1<Q2[!w}%\!w}&SO1S2]!w}3\!w}&!sD$^!w}0\!w}&!sA$_!w},!#:M7LQ2F!u#-FO1S2`!v3$!s1$af6Q2If4!ts%b!sP-b!zP7f4!uP%cO2S2dQ2c!s^%eQ2c!uS&!#E#$2fO1Q!zJ5!s<$QO3S2g!uF-!s<$RO3S2hO2!#<v%2PO2S2iQ1wQ2gQ2h!s='QO2S2j!s4'RO2S2k!#=C=!ut-2`Q!ud&!x^-FO1Q2a!uJ%l!uB%m!uz-m!}L9l!sW%nO2Q2n!s\%oQ!s5$1<Q2!|6$S2p!ux8p!ux+q!ux-p!ux+rO2Q!um&qQ2rQ2jQ!uW%!#>$8!}`,28!}[$n!}[J2S!u]-S!|5&!yg$sf7Q!|+:!sF$tQ2s!uv%u!|/3v!v&%w!t%-w!|/9v!sh%xO2Q2!#C|$2yQ!s5$1<Q2!#C|$2zO1Q!|#5!s<$!{w1!s9$!{oFE!tg-EO1S2{!um$!s1$|!{o0}!sP-}!xs'!{W-~!{W,~!t{$30!x]7!s<%QO3S31!t~,!s<%RO3S32!x]+31Q32!x],!u;E2{Q!u'&!wh-EO1S33Q2|!v~$3!uD%35!uD,35!{983!~6%36O2Q36!s\%7Q!s5$1<Q37!uZ%8!uZ88!uZ+9!uZ-8!uZ+:!uZ,9Q3:!{9A!{M9g!{47!#?$,!#S01!#Dn,33!#8e$3;Q!#>'63<!v9-<!{m%3<O1S3=!vy&!#=z5!sO$3=!vP%>O2f4Q3>!{r23?!vc%@!#CX+3@O1Q3?!#CX%3AO1!ss$A!}d%CQ3A!#:e$3A!#Bd13!#C@&1bQ3B!sk-Q3!#CE1S3C!wi8C!wi&!wf-C!wf&!|B&2A!#379!w+'C!vx32t!#ET%TQ2S!vu3D!vu-D!vu&DO1S3E!#3d,Q1Z!#3e-!sO$3E!vu%FO2f5Q3F!vu3G!vu%H!vu-HO1Q3G!vu'I!vc&I!v83J!vc-J!sY0K!#3n6!s<%!#3n/!s9%!#3n+3;!#6c<!#V=;^!#AJlOVS3L!#AH13L!#AH33MQ3L!wg3N!wg-N!wg&NO1S3Of8Q1Uf7f!w-$P!wp,6!wp-NO1Q3O!wp%QO2f6Q3Q!wp3R!wp%S!wp-SO1Q3R!w='T!tm&U!w_-U!sH0V!#AX$3LO1S3W!wg3!sD$8!sD&X!wo0!sA$9!sA&Y!#FW-5Q2WO2S3Z!x%C!wy-_!w{mOVS3[!wy3[!wy5\!we-\!we&\O1S3]f9Q1Uf8f7O2S3^!we%f0f7!wd-\O1Q3]O2O1!wZ3!#bZ$3`!wZ-`O1Q3_!w8'a!tN&b!wZ-b!sH0c!wZ&[O1S3d!wZ3c!wZ&!sD$e!wZ0c!wZ&!sA$f!#=C>!wG$3!#Y^,3MO1S3g!t~$!s1$hf8Q3Pf!#:G%i!uE-iO1f6!tz'j!uD&k!uD-k!sG/lO1Q!yo5!s<$XO3S3m!u6-!s<$YO3S3n!#E|'3!yb$oQ1wQ3mQ3n!s='XO2S3p!s4'YO2S3q!#=l:!ud13gQ!uT&!x?-MO1Q3h!|}%r!uj%s!uj-sO1Q3r!uJ'!#7=$S3u!uk-u!sH0v!ul8v!ul+w!ul-v!ul+xO2Q!ua&wQ3xQ3pQ!uK%!#Ep:5Q2uO2S3y!|yB3[!xX-[!{S&!y<$zf9Q!{J:[O1Q3z!{J7{!v?%|!v?-|O1Q3{!uu'}!v?&~!v?-~!sH/40O1Q!{B4!s<%!{:0!s9%!{2F!#U@,3LO1S4!u[%!s1$2!{2/43!u,,43!zi-44!u+%45!u+,45!sG/6!xD7!s<%XO3S47!u--6!xD'48!xD+47Q48!xD,!uCE41Q!u3&!w^-LO1Q42!zi$49!uI%:!uI-:O1Q49!u%';!uJ&<!uJ-<!sH0=!uK8=!uK+>!uK-=!uK+?!uK,>Q4?!ziA!z}8!#=q:3T!yK-TO!#:K,4@!ty8@!ty&!tv-@!tv&!#?+&!#:%93a!t9-aO!#7&,4A!z^8A!z^5A!z^@3j!t0-j!yb/B!uB8B!w=+C!t2-B!w=+D!w=,CQ4D!yb=3t!tG-tO!#4J,4E!tH8E!tH+F!tH-E!tH+G!tH,FQ4G!#4JA!#4@:3}!te-}O!~p/H!w88H!w85H!w8@44!{P-4!w8/I!un8I!un+J!t2-I!un+K!un,JQ4K!w8=4;!tG-;!|q0L!tH8L!tH+M!tH-L!tH+N!tH,MQ4N!|qU!w`8!#KL73J!#Hn7J!#Hn4J!#HnE!#E9$!#;D3UO!}^3!s9%!}^B!#AS$!#A=3b!y/4!s9%!y/93k!ta8k!wI+O!sn-k!wI+P!wI,OQ4P!xk:!#>:$!t'4u!t'+Q!t'-u!t'+R!t',QQ4R!|`W!#<C$!v:4~!v:5~!v:=45!u57!s<%!u5$S!sn,!s<%!u5$T!u5,SQ4T!v::4<!t'8<!t'+U!t'-<!t'+V!t',UQ4V!#9Uj!#9F$!wp4TO!zX4TO!zXFa!wD8a!wD5a!wD=3j!ta8j!v?+W!sn-j!v?+X!v?,WQ4X!zX;t!t'8t!t'+Y!t'-t!t'+Z!t',YQ4Z!zXX}!v:8}!v:5}!v:=44!u57!s<%!u5$[!sn,!s<%!u5$\!u5,[Q4\!zX;;!t'8;!t'+]!t'-;!t'+^!t',]Q4^!#7<h!#7x_!w=/1!#\%$KQ!#cV+I!#G?+1IO1S4_Q1Af2Q!$$H$JO2Q1J!#Dt$`!#R}%<Q4`O!#|6,!$$z,0!s:$2Q1Zf0!#Ei&JQ1[!t%&!#lU$4b!x8$4b!#JV14c!sE%!$5K$O!$7\1!tv'4_Q4a!tn&f0O2Q4!#g7$4e!u?,4e!#e9$!u<&4dO2Q4d!sM%f!s5%1<Q4fO!#~LA4e!#G_,eO1Q!tq%O2S4g!#ar$4g!sj%CQ4g!v=%4g!#^514hO1S4i!sT$h!sT%BQ4h!t$&4i!s{+Q4h!sa1!s4?S4j!#U]$1@O1S4k!zf3!sD$8!sD&l!|`/!sA%9!sA&m!|h%e!y=16Q1@!$FO'4nO1Q!t05!s<$!t$1!s9$!sx'pB0120!s+$1!s+$2i24:is_reqbits!s:$4i25!s:&wrap!s:$5i26;is_self_blk!s;$6i276is_wa!s_%7i287is_bac!sG%8i297is_san!tI%9i2:8is_code!sZ%:i2;7is_wor!sZ%;i2<7is_len!sH%<i2=7is_next!s7$=i2>7is_hav!s|%>i2?8is_ndis!sI%?i2@!sZ$len!s7$@i2A!sI$cod!s[%Ai2B;is_dist!uq+Bi2C:!tK%!s:+Ci2D!sO'!sd+Di2E!sO&!s:+Ei2F8is_extra!s8$Fi2G9is_offse!th%Gi2H9!s_%gth!s9$Hi2I!vU$!t@'Ii2J!uW$old!s7$Ji2K=is_window!wF+Ki2L9!s=+!s9$Li2M8is_w!vL+Mi2N!s8$!vM+Ni2O!s8$siz!s8%Oi2P!s8$!tQ+Pi2Q!tQ$ea!tQ%Qi2R8is_total!s8$Ri2S!x:$he!x]&Si2T7is_dmax!s7$Ti2U8is_flag!s~%Ui2V;!x&&dic!tq%Vi2W!xr$!z+'Wi2X!xr$a!x>&Xi2Y7is_m!w2'Y!$Kih!|^&Vi2Z1in0112Z0001V112Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125!}'$[1!vB%[o").
Qed.

Lemma leave_tail_dt : forall flush s c r,
  zs_data_type (zr_strm (snd (leave_tail flush s c r))) =
  is_bits s + (if negb (is_last s =? 0) then 64 else 0) + (if is_mode s =? TYPE then 128 else 0)
  + (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0).
Proof. intros flush s c r. unfold leave_tail. cbv zeta. destruct (_ && _); destruct s; reflexivity. Qed.

Lemma leave_p_dt : forall ans1 ans2 flush s1 s2 c r, InflateIeqHarness.AQ ans1 ans2 -> icoreq s2 = icoreq s1 ->
  zs_data_type (zr_strm (snd (fst (inf_leave_p ans2 flush (mkW s2 c r)))))
  = zs_data_type (zr_strm (snd (fst (inf_leave_p ans1 flush (mkW s1 c r))))).
Proof.
  intros ans1 ans2 flush s1 s2 c r A E. unfold icoreq in E.
  assert (Ews : is_wsize s2 = is_wsize s1) by congruence.
  assert (Em : is_mode s2 = is_mode s1) by congruence.
  assert (Ewb : is_window_blk s2 = is_window_blk s1) by congruence.
  assert (El : is_last s2 = is_last s1) by congruence.
  unfold inf_leave_p, RESTORE, leave_need. cbv zeta. cbn [w_s w_c w_r].
  cbn [is_wsize is_mode is_window_blk is_last is_bits iset_bits iset_hold].
  rewrite Ews, Em, Ewb.
  destruct (_ || _); cbn [fst snd].
  2:{ rewrite !leave_tail_dt. cbn [is_bits is_last is_mode iset_bits iset_hold]. rewrite El, Em. reflexivity. }
  destruct (is_window_blk s1) as [wb|]; cbn [fst snd].
  - rewrite !leave_tail_dt. rewrite !(proj1 (uw_core_dtv _ _ _ _)), !(proj1 (proj2 (uw_core_dtv _ _ _ _))),
      !(proj2 (proj2 (uw_core_dtv _ _ _ _))). cbn [is_bits is_last is_mode iset_bits iset_hold]. rewrite El, Em. reflexivity.
  - destruct ans1 as [[b1 g1]|], ans2 as [[b2 g2]|]; cbn in A; try contradiction; cbn [fst snd]; [| reflexivity].
    rewrite !leave_tail_dt. rewrite !(proj1 (uw_core_dtv _ _ _ _)), !(proj1 (proj2 (uw_core_dtv _ _ _ _))),
      !(proj2 (proj2 (uw_core_dtv _ _ _ _))). unfold uw_fresh. cbn [is_bits is_last is_mode iset_bits iset_hold iset_window iset_window_blk].
    rewrite El, Em. reflexivity.
Qed.

(** ** the two padded runs, back on the plain records *)
Lemma padr_inj : forall r1 r2, InflatePad.padr r2 = InflatePad.padr r1 -> r2 = r1.
Proof.
  intros [a1 b1 c1 d1 e1 f1 g1 h1 i1] [a2 b2 c2 d2 e2 f2 g2 h2 i2] E. unfold InflatePad.padr, irset_in, irset_next in E.
  cbn in E. injection E. intros. f_equal; lia.
Qed.
Lemma padc_eq : forall c1 c2, InflatePad.padc c2 = cdt (InflatePad.padc c1) (ic_data_type (InflatePad.padc c2)) ->
  InflateIeqFrame.cfr c2 = InflateIeqFrame.cfr c1 -> c2 = c1.
Proof.
  intros [a1 b1 c1 d1 e1 f1 g1 h1 i1 j1 k1] [a2 b2 c2 d2 e2 f2 g2 h2 i2 j2 k2] E D.
  unfold InflatePad.padc, cdt, icset_next_in, icset_input, icset_data_type, InflateIeqFrame.cfr in E, D. cbn in E, D.
  injection E. injection D. intros. subst. f_equal. lia.
Qed.
(* [14]                            the same with the padded records carrying any total_in, the plain ones equal on it *)
Lemma padc_eq_tin : forall c1 c2 t1 t2,
  InflatePad.padc (icset_total_in c2 t2)
  = cdt (InflatePad.padc (icset_total_in c1 t1)) (ic_data_type (InflatePad.padc (icset_total_in c2 t2))) ->
  InflateIeqFrame.cfr c2 = InflateIeqFrame.cfr c1 -> ic_total_in c2 = ic_total_in c1 -> c2 = c1.
Proof.
  intros [a1 b1 c1 d1 e1 f1 g1 h1 i1 j1 k1] [a2 b2 c2 d2 e2 f2 g2 h2 i2 j2 k2] t1 t2 E D T.
  unfold InflatePad.padc, cdt, icset_next_in, icset_input, icset_data_type, icset_total_in, InflateIeqFrame.cfr in E, D.
  cbn in E, D, T. injection E. injection D. intros. subst. f_equal. lia.
Qed.

(** ** THE CONGRUENCE, at any variant with the auxiliary fields, for two window grants of the same block *)
Theorem inflate_p_seq2 : forall iv, iv_aux iv = true -> forall ans1 ans2 s1 s2 zc fl, InflateIeqHarness.AQ ans1 ans2 ->
  InflateCarDef.CAR s1 -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> SEQ s1 s2 ->
  snd (inflate_p iv ans2 s2 zc fl) = snd (inflate_p iv ans1 s1 zc fl)
  /\ RZS (fst (inflate_p iv ans1 s1 zc fl)) (fst (inflate_p iv ans2 s2 zc fl))
  /\ zs_data_type (zr_strm (snd (fst (inflate_p iv ans2 s2 zc fl)))) = zs_data_type (zr_strm (snd (fst (inflate_p iv ans1 s1 zc fl)))).
Proof.
  intros iv AUX ans1 ans2 s1 s2 zc fl A (U & WC & _ & _) ZC N4 SQ0.
  (* the head-erased states: UIc and WCL hold of the first, SEQ of the pair *)
  set (t1 := iset_head s1 0). set (t2 := iset_head s2 0).
  assert (UT : UIc t1) by exact U. assert (WT : WCL t1) by exact WC.
  assert (SQ : SEQ t1 t2) by (apply SEQ_sethead; exact SQ0).
  assert (EH : is_head s2 = is_head s1) by (destruct SQ0 as [C _]; unfold icoreq in C; congruence).
  pose proof (InflatePHead.inflate_p_head iv ans1 s1 zc fl 0) as H1. pose proof (InflatePHead.inflate_p_head iv ans2 s2 zc fl 0) as H2.
  pose proof (inflate_p_keephead iv ans1 s1 zc fl) as K1. pose proof (inflate_p_keephead iv ans2 s2 zc fl) as K2.
  fold t1 in H1. fold t2 in H2.
  enough (G : snd (inflate_p iv ans2 t2 zc fl) = snd (inflate_p iv ans1 t1 zc fl)
              /\ RZS (fst (inflate_p iv ans1 t1 zc fl)) (fst (inflate_p iv ans2 t2 zc fl))
              /\ zs_data_type (zr_strm (snd (fst (inflate_p iv ans2 t2 zc fl))))
                 = zs_data_type (zr_strm (snd (fst (inflate_p iv ans1 t1 zc fl))))).
  { rewrite H1, H2 in G. clear H1 H2.
    destruct (inflate_p iv ans1 s1 zc fl) as [[a1 z1] q1]. destruct (inflate_p iv ans2 s2 zc fl) as [[a2 z2] q2].
    cbn [fst snd] in G, K1, K2 |- *. destruct G as (Eq & (Z & S) & D). cbn [fst snd] in Z, S.
    split; [exact Eq|]. split; [| exact D]. split; [exact Z|]. cbn [fst].
    apply (SEQ_unhead _ _ 0); [congruence | exact S]. }
  clearbody t1 t2. clear H1 H2 K1 K2 EH SQ0 U WC s1 s2.
  (* a stream error: both runs return at once *)
  assert (EC : inflateStateCheck t2 = inflateStateCheck t1) by (unfold inflateStateCheck; rewrite (SEQ_mode t1 t2 SQ); reflexivity).
  destruct (inflateStateCheck t1) eqn:Hc.
  { unfold inflate_p. rewrite Hc, EC. cbn [fst snd]. split; [reflexivity|]. split; [| reflexivity].
    split; [| exact SQ]. unfold zret_dteq. repeat split; reflexivity. }
  rewrite (InflateCall.inflate_p_W1M iv ans1 t1 zc fl Hc), (InflateCall.inflate_p_W1M iv ans2 t2 zc fl EC).
  set (c0 := icall_of_zcall zc).
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc t1 zc UT ZC N4 WT) as PI. fold c0 in PI.
  (* the padded entry records are twins *)
  assert (WQ : WEQ (wpad (W1M t1 c0)) (wpad (W1M t2 c0))).
  { rewrite !InflatePad.wpad_eq. unfold W1M. cbn [w_s w_c w_r].
    pose proof (s_entryM_fields t1) as (E1 & E2 & _). pose proof (s_entryM_fields t2) as (F1 & F2 & _).
    rewrite E1, E2, F1, F2.
    replace (is_hold t2) with (is_hold t1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    replace (is_bits t2) with (is_bits t1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    rewrite <- (cdt_self (InflatePad.padc c0)) at 2.
    apply WEQ_SEQ; [apply SEQ_entryM; exact SQ | reflexivity]. }
  pose proof (InflateIeqLoopC.I_loopc iv fl _ _ _ _ HNI4 HNO AUX _ _ PI WQ) as [EF WQ'].
  (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in): the padded exit records are
     the plain ones but for total_in; the two plain total_ins agree by InflateTin.inf_loop_tinS (both kept, or both
     the DICT sum over the same entry total_in, registers and avail_in) *)
  destruct (InflatePad.inf_loop_pad_ex iv fl (W1M t1 c0)) as (tq1 & EQ1 & _).
  destruct (InflatePad.inf_loop_pad_ex iv fl (W1M t2 c0)) as (tq2 & EQ2 & _).
  pose proof (InflateTin.inf_loop_tinS iv fl (W1M t1 c0)) as T1. pose proof (InflateTin.inf_loop_tinS iv fl (W1M t2 c0)) as T2.
  rewrite EQ1, EQ2 in EF, WQ'. cbn [fst snd] in EF, WQ'.
  pose proof (InflateIeqFrame.inf_loop_cfr iv fl (W1M t1 c0)) as D1. pose proof (InflateIeqFrame.inf_loop_cfr iv fl (W1M t2 c0)) as D2.
  destruct (inf_loop iv fl (W1M t1 c0)) as [stop [sa ca ra]]. destruct (inf_loop iv fl (W1M t2 c0)) as [stop' [sb cb rb]].
  cbn [fst snd w_c] in EF, D1, D2. subst stop'. cbn [W1M w_c] in D1, D2. cbn [fst snd] in T1, T2.
  cbn [fst snd] in WQ'. rewrite !InflatePad.tin_set_eq, !InflatePad.wpad_eq in WQ'. destruct WQ' as (Ec & Er & SQ'). cbn [fst snd w_s w_c w_r] in Ec, Er, SQ'.
  apply padr_inj in Er. subst rb.
  assert (Eai : ic_avail_in cb = ic_avail_in ca) by exact (f_equal ic_avail_in Ec).
  assert (Etin : ic_total_in cb = ic_total_in ca).
  { destruct stop as [|rc]; cbn [InflateTin.tinS] in T1, T2.
    - unfold InflateTin.tinw in T1, T2. cbn [W1M w_c] in T1, T2. congruence.
    - unfold InflateTin.tinR in T1, T2. revert T1 T2. destruct (rc =? Z_NEED_DICT); intros T1 T2;
        unfold InflateTin.tinw in T1, T2; cbn [W1M w_c w_r] in T1, T2; [rewrite T1, T2, Eai; reflexivity | congruence]. }
  assert (Ecb : cb = ca) by (apply (padc_eq_tin ca cb tq1 tq2); [exact Ec | congruence | exact Etin]). subst cb.
  replace (chk_guard sa (InflatePad.padr ra)) with (chk_guard sa ra) in SQ' by (destruct ra; reflexivity).
  destruct stop as [|rc].
  - (* the leave *)
    destruct (leave_p_cong ans1 ans2 fl sa sb ca ra A SQ') as [EA R]. split; [exact EA|]. split; [exact R|].
    apply leave_p_dt; [exact A|]. destruct SQ' as [C _]. exact C.
  - (* a return: the loop's own call record *)
    cbn [fst snd w_s w_c]. split; [reflexivity|]. split; [| reflexivity].
    split; [unfold zret_dteq; repeat split; reflexivity|].
    cbn [fst]. unfold SEQ. eapply SEQX_mono; [| exact SQ']. unfold chk_guard. intros ->. reflexivity.
Qed.

(** the same window grant on both sides *)
Corollary inflate_p_seq : forall iv, iv_aux iv = true -> forall ans' s1 s2 zc fl,
  InflateCarDef.CAR s1 -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> SEQ s1 s2 ->
  snd (inflate_p iv ans' s2 zc fl) = snd (inflate_p iv ans' s1 zc fl)
  /\ RZS (fst (inflate_p iv ans' s1 zc fl)) (fst (inflate_p iv ans' s2 zc fl))
  /\ zs_data_type (zr_strm (snd (fst (inflate_p iv ans' s2 zc fl)))) = zs_data_type (zr_strm (snd (fst (inflate_p iv ans' s1 zc fl)))).
Proof. intros iv AUX ans' s1 s2 zc fl. exact (inflate_p_seq2 iv AUX ans' ans' s1 s2 zc fl (AQ_refl ans')). Qed.

(** ** SEQ_INFL16,       's text: the driver's model (ivar_16) *)
Theorem SEQ_INFL16 : forall ans' s1 s2 zc fl, InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateIeq.SEQ s1 s2 ->
  snd (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl) = snd (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)
  /\ InflateIeqApi.RZS (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)) (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))
  /\ zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))))
     = zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)))).
Proof. exact (inflate_p_seq ivar_16 eq_refl). Qed.

(**              , the W case: the model's grant and J6U's carry the same block but different garbage (hooksD's G0
    against the memory bytes). InflateIeqHarness.AQ ans1 ans2: both None, or Some (b, g1) and Some (b, g2), any g1 g2 *)
Theorem SEQ_INFL16G : forall ans1 ans2 s1 s2 zc fl, InflateIeqHarness.AQ ans1 ans2 ->
  InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateIeq.SEQ s1 s2 ->
  snd (HarnessFacts.inflate_p ivar_16 ans2 s2 zc fl) = snd (HarnessFacts.inflate_p ivar_16 ans1 s1 zc fl)
  /\ InflateIeqApi.RZS (fst (HarnessFacts.inflate_p ivar_16 ans1 s1 zc fl)) (fst (HarnessFacts.inflate_p ivar_16 ans2 s2 zc fl))
  /\ zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans2 s2 zc fl))))
     = zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans1 s1 zc fl)))).
Proof. exact (inflate_p_seq2 ivar_16 eq_refl). Qed.
(* LIA_LEAK firewall: the kits loaded above set zify's division flag to false; every loader of this file gets back the
   default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
