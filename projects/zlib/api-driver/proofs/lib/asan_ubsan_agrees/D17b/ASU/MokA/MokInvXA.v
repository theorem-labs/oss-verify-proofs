                                                                                                                 
                                                                                                             
                                                                                                                     
                                                                                   
                                                            
                                                                                       
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanSound.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA MokKernA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_MokInvXA () := KReplay.lz_vm "##CKI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2ltK!s`?1!s`<7div_mod!se,4Init9Datatypes4list01I4!sg&9micromega:ZM!s1';!s|%Proof00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE2!yg=8positive03K!v?A1!sF<6option02!vAF7!uKI1!x;<8B!sq&C!{+@CZ!sT$Checker_soun!{~35Logic2eq01!y2=bool00K!sFA!sf3!t$,0!ttA=!tt0C!|<<4f!{#5!t3%5False!#3U=3add!sC=mul!sC=div!sC<6modulo!sF<=mod_pos_bou!u1:3and!#5^?e!v/69SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW3!tg7not!uOAneg!uO%!sM+5!t;$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3Bdiv_le_lower!tF%!#81A!}@7!#81:2!}HD5Psatz06!sOK5!sOK4!#4i=3Pol!#3z-!#;P53!t6K2!vM<3nat!sEC1!t5K3!uEC3!uE@2!seC!#7mG!x=L7!y:N1!tHG!vF7!#>++3!#8kE5!sJF3!#97H!wR?!#;\%!sIF5".
Open Scope Z_scope.

                                        
Lemma range_pages_length_le2 : forall lo len, 0 <= lo -> 0 < len ->
  Z.of_nat (length (range_pages lo len)) <= len / 4096 + 2.
Proof.
  intros lo len Hlo Hlen. unfold range_pages. rewrite pages_from_length.
  pose proof (Z.div_mod lo 4096 ltac:(lia)). pose proof (Z.mod_pos_bound lo 4096 ltac:(lia)).
  pose proof (Z.div_mod (lo + len - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (lo + len - 1) 4096 ltac:(lia)).
  pose proof (Z.div_mod len 4096 ltac:(lia)). pose proof (Z.mod_pos_bound len 4096 ltac:(lia)).
  rewrite Z2Nat.id; lia.
Qed.

Lemma div_add_le : forall a b c, 0 < c -> a / c + b / c <= (a + b) / c.
Proof.
  ltac2:(KReplay.run1z (kr_t_MokInvXA ()) [] "#$<+p%1p%2p%3p'2g0000S10Q!s%$g000NS11g000jS12f0O2S13g001HS14f3f1!sL%1iS15g002IS16O1g0035S17Q!s3'US18Q10f1O2g0043S19Q10!sB$4QS1:g0055S1;!s;'5`S1<g006?S1=Q1=g006_S1>g007?S1?Q!sQ&Q1<Q!sG$Q!sB%cS1@!t`%8N!u9$2O2S1Ag0091S1Bg009XS1C!sI%:;S1DO2S1EO4g00:`S1FO7S1Gg00;@S1HQ1=!t\$;b!t>7Q!tU9Q!tP$Q1Eg00<FS1IQ1AO4Q!t%%JO6S1KO8g00<m!sd,>O2S1Lg00=Of0f2g00>Ag00>[S1Mg00?;S1N!vX$?[S1OQ!s;$@5f0f2O2Q1NO3dg00@a!uh%f1O3O4S1Pi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123S1Q!su$3Q1O!x$$Q12O3S1Rg00A@S1SpB1000!s++!sY$Tf0f2f1O2i247__arith!t'$4O!sn'3g00A]S1Ug00B:S1Vf1g00BWS1Wf3f1O2!u^$C4S1X!s6'O3g00CTS1Yf4!t,$3g00D;S1Zg00DVS1[Q12Q1Xf4f!x]$\O2Q11Q1\f2O!v?$4f4!tF$E2S1]f5f3O2Q!s[$f5O2S1^!s3&4!s='Q1Xf7f5O2O2!u\/g00EcS1_f6!sQ,f6O2S1`Q!sk'Q1Wf8!s;%a!sd1Q14!s{%g00FTS1b!v/&5!vw&cO1!s8&8Q1UQ1Vf6Q1aO!t[$!sx$O2O3!sq'Y!s9%!u]$!tR$Q1Z!u2,9f7O2S1d!sG&df7!uA,g00FmS1e!sK%Q11f7!|4&f!sj$1f8Q1Xf:f8O2S1g!u^&g!sJ$!sj-GTS1h!sL%!u+,!u>$i!s6%Q1Wf;f9O2!s=$!s^+H:S1j!s?'!s^$9!s^&k!s^'Xf<f:O2S1lf<!uh,W!s<'m!sK&=f;O2S1n!s5$QQ!z:$=f<O2!z/%i251r!s1$5i261q!s1$6i272H5!s2$7i282H4!s2$8i292H3!s2$9i2:2H!sl%:i2;2H1!s2$;i2<6__sat!s6%<i2=!s6%!sR%=!{I+4!x-&3Q1Wf4f3!zC%X!s1'O3Q1Yf5!s5$3!w~05f4O2S1o!w~&of4!{u&H`Q1Uf7f6O2f5!t+$W!yb%Q1Wf6!zh%f4Q1]!s3%Q1`!s%$!s~'8!xo/!vo']!yY'!{,$!x\$p!s3&7!{o,g!s]3_!st%Q1pQ!sV'Q1Wf:f9!t15_!y7'!s|$!x+$q!s3&9!t1,m!|65!y6&bQ1k!{|+<!vt&:!sX$Q1l!{v1!y4$!{v&!s0$!vv+n!s>&nf;!tq,Q1e!yX%Q11f;!{D$!{e&<Q1Xf>f<O2S1r!tt&r!{e0Q1h!sG%!th,2!xk'Q1Wf?f=O!{]/Q1j!s:'!sV$=!sV0Xf@f>O2f@!{R/!s9$!sE&Af?!s2&4fAf@!v7&!sp$@!sp$!vA+B!vA&AQ1WfBfA!z7'!s1&!vM/!s9$!vM&A!vM0XfCfBO2S1s!sG&sfB!vV1!sF$Q11fB!vV/CQ1XfDfCO2S1t!vV&t!vV4!sG$!t}&C!vV2EfD!vV4!s:&!sV$D!vV2FfEO2fF!vV/!s9$!sE&GfF!s2$p-0p-!#@_%!s%2g00ILS1uQ16g00IlS1vg00JXS1w!sD%KAS1x!sR$!s7'jS1y!s1%LSS1z!s1%M4S1{Q1DO1O2S1|g00MRS1}!sC%N;S1~Q!s%Xg00NZS20O1O1S2!s'$2O1S23O1S24O1S25O1S26O1S27O1!sM%8O1S29!s2%:!s;%O1S2;!tk$2<O3S2=Q!tk$Q23O2S2>O3S2?Q2?O3S2@!ua%Q!um$g00O9S2A!s1&bS2B!sB$!um&PCS2C!um'2DQ1D!sA%!#9G$2EO4S2FO2S2G!s{'y!tD$F!tM'9O2S2HO3S2I!s9'0O2S2JO3S2KO3S2L!t]/Q!so3!t\%|Q1DQ2EO4Q!sr%M!sK'!sx%!tZ$N!sY&1|!s='7O2S2OO3S2PO3S2QO3S2RO3S2S!tA92=!si4:O2S2TO3S2UO3S2VO3S2W!sd:<!s['4O2S2XO3S2YO3S2Z!sV1!w1&PaS2[!s1%QBS2\Q2\!w-%1S2]Q2FO!x#$^Q!sj%_!sj1^!t9'5O2S2`O3!xA2QgS2a!sG$C!s~/bO2S2c!tW/Q2DO2S2d!sv&1~Q!zI$2S2eO3S2fO3S2g!tJ1!sf'!tP&8O2S2h!tu$O3S2i!sM,2`O3!s$'S2j!s3,g00RPS2kO2S2lQ!}R$Q1v!t40!vq&I!s/'O!t='!tj$mO3S2nO3S2oQ2o!ut+!{@1!tQ$L!v91!u4,!w},!yb'2PQ2NO3S2pO3S2qO3!sa52WO3S2r!s=4ZO3S2s!wi32K!sh3^Q2q!s:6!yl$t!tU'!xY2!wl%!y@&S<S2u!x=$!y8+v!t6$S2w!s]1vQ!{Q%x!s=4!t<$y!s=4!y}$z!vK:d!t3$!u13!yx+]!yI%{Q!yG%|!uA'i!su:h!u~$O3S2}!sH'!}-%!#3a${!zr,O2S2~Q2<O3!~o'~Q2T!sb$30!yh,!s$=Q!y}$31!y}&!z-+!s8+!z7+!yT+!~?+!}p3GQ2QO3S32!s=4JO3S33Q!{K/!tG&4!{F?!sg&e!{C'6O2S35O3Q35O3S36Q36!{C>!s/&p!sL$!wb3nQ2n!sb,!zq'!zc3cQ32!{M53!st,!zU+!sC&^Q2p!sC,!#4D32J!sC,!yy'!yk3v!vd&7!s=4!vd$8!s]'|!uf:d!sO$!t6,!y{>p!sN$!y?IO!wz,9!y:'!x'4!|F6!v,-!u_'!u:+!sL%35!x>$!v~-5O!{#$:!tF2;!zc<!s85!tj+!t|5!sn+!u,,<!t_'!#=41;O!xm,2X!s/'N!s/'P!w1&!tt0<!t5'<!t54!xX5`O3Q!u^%!sd&=!ts3!sv5!sJ}!#9[AmQ2OO3S3>O3S3?Q3?!v:,!#@3&!#>y;XQ2UO3S3@O3S3A!s<'!#7;&!#7,4!sO%B!s=1!{J-3@!y:%C!sh'!#<t&!#611!#C5,Q2bO2!#A_/!s~,!|j%DO!{]?E!vM'!s/=!v_2!u#,Q!#4363>Q!vj%F!s\1!#:q+!t|$FO3O2Q2G!sd+!v^+!#6h'3!sA+!vP'!#3E'!|{+!vI5!~p6Q!ts$!v#;!v%+G!uo'G!uoCp!tC'TQ2>!sj&!sP83!#9U'>Q2TO3S3H!vO5HQ3H!sg3{!w&->!t-5!#<s'u!#;y'Q3F!sk53A!s:62!s:6!t0=\!#>$$1O2Q2f!sL3J!#8K$!vy9!vu&I!vu'I!z%E!s/,!wS4!sn~!sne5Q16O1!u{7!s$~!s$4Q!#k`+SaS3JQ10Q!s+%!#kl$4O2f2!s2&6O2O4f1!sF05O2f3!s2&7O2O4O4Q!#l?%Q1:!#j38!s=:JQ!#k,%!#jlAC!y]$u!{//S3KQ1I!sA-!#DE,3L!#k9%O8!t/,!th~!te'2S3MQ!#la-!tN]!#ms@Q1B!#mn,3NQ!#nl+T?S3O!sz[3K!sz&g00TcS3P!sX7f9O6!uQ_G!s_+!twXAg00UGS3Q!t|,!sXA3K!vM$E!wZ'7S3R!u4]K!y/I3LQ1Ig00UnS3S!#N_$VQS3T!w2&3MO3Q3KO3!zg~!zg7\!|Q1U!|Q-]O2S3V!t^~!t^9!|G'W!|Gi!{r,Q!{m^U!yo'!{h::!{h~!{hFQ3Q!tr-!zFAU!{c4X!{c~!{c&VQ1IQ!{^$Q!{Y,WO3Q3U!{Yf!v;F!{-'!t1D!srE!vZ+S3Y!{BJ!tR%W!u_+!ua~Q!#;2'!t1C!u4RM!u4N3R!sHDX!uxDG!yrJ!yf+!yu%WQ3MO3O3!u'$!s9%VQ3L!y}-!s$?Q1LQ1P!$%Y$!$%M$!$%D$!$%<$i2>4__x!s4%>i2?4__x3!s4$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x7!s4$Ci2D4__p!$&F$Di2E4__p!t0%E!#nj=!#ok%0!#ok,f7f5!#od+R!#yu+2O3S3Z!s?'1f2!#q_-3f9O2f:!#qL+1Q12!$%J$ZQ1qQ11f:!#yp$!sG&3ZQ!$'u&!t1&9!#so%5f7O2f;!#sa-c!sI&;f9!s;,!s8$6!u0&i!s<'!$#W'f=O2f@!t_28!#tD,!#ud$1f>!#y\-Q1k!tf3=!#xr&f;O2f?!tf/!sm$=O2S3[!s3&;O2Q3[!sF%!sL0?O2S3\!s3&<O2Q3\!sL1!td'BO2S3]Q11fBf<!#vk$ZQ!s7'=!s7%1!u5+[Q1Vf?Q1Uf@!#wA&UfBfC!#{~2!s+t123!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ef0Q1[!$'Y$2Q1[!$1t$2f1f8fIfJf2f9fHf3f4f5f6f7f:f;f<f=f>f?f@fCfEfGOH!$&f&F2r!|h%Fi2G2q!s2%Gi2H3H1!$%q$Hi2I3H1!}0%Ii2J3H1!sM%Ji2K2H9!s2$Ki2L2H8!s2$L!s+$!$'O$6i2M2H7!s2$Mi2N2H6!s2$N!s+$!s>%!s\%9i2O!$'9$!$'q$Oi2P!s6%!$+5$Pi2Q!s6%!t$%Qi2R!s6%!sx%RO!s>%:!s+$;i2S2H!tv%Si2T1!uh%Ti2U2Hc!~-$Ui2V1!s1%Vi2W1b!s1$Wi2X1a!s1$Xo").
Qed.

Lemma shad_diff : forall mb e, 0 <= mb -> mb mod 8 = 0 -> mb <= e -> shad e - shad mb = (e - mb) / 8.
Proof.
  intros mb e H1 H2 H3. unfold shad, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  replace (e - mb) with (e + (- (mb / 8)) * 8) by (pose proof (Z.div_mod mb 8 ltac:(lia)); lia).
  rewrite Z.div_add by lia. lia.
Qed.

Definition sec_pages (l : list (Z * Z)) : list word :=
  flat_map (fun iv => range_pages (shad (fst iv)) (shad (snd iv) - shad (fst iv))) l.

Lemma sec_pages_length : forall l,
  (forall mb e, In (mb, e) l -> 0 <= mb < e /\ mb mod 4096 = 0 /\ e mod 4096 = 0) ->
  Z.of_nat (length (sec_pages l)) <= fold_right Z.add 0 (map (fun iv => snd iv - fst iv) l) / 8 / page_size
                                      + 2 * Z.of_nat (length l).
Proof.
  unfold page_size. induction l as [|[mb e] l IH]; intros H; [cbn; lia|].
  cbn [sec_pages flat_map map fold_right fst snd length]. fold (sec_pages l). rewrite length_app, Nat2Z.inj_add.
  destruct (H mb e (or_introl eq_refl)) as (H1 & H2 & H3).
  assert (H8 : mb mod 8 = 0).
  { pose proof (Z.div_mod mb 4096 ltac:(lia)). rewrite H2, Z.add_0_r in H0. rewrite H0, Z.mul_comm.
    replace 4096 with (512 * 8) by reflexivity. rewrite Z.mul_assoc. apply Z_mod_mult. }
  rewrite (shad_diff mb e) by lia.
  assert (P : 0 < (e - mb) / 8).
  { pose proof (Z.div_le_mono 8 (e - mb) 8 ltac:(lia)). rewrite Z.div_same in H0 by lia.
    assert (4096 <= e - mb).
    { pose proof (Z.div_mod mb 4096 ltac:(lia)). pose proof (Z.div_mod e 4096 ltac:(lia)). lia. }
    specialize (H0 ltac:(lia)). lia. }
  pose proof (range_pages_length_le2 (shad mb) ((e - mb) / 8)
               ltac:(unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos mb 8 ltac:(lia) ltac:(lia)); lia) P) as R1.
  rewrite Z.div_div in R1 by lia. change (8 * 4096) with 32768 in R1.
  specialize (IH ltac:(intros mb' e' Hin; apply H; right; exact Hin)).
  rewrite !Z.div_div in * by lia. change (8 * 4096) with 32768 in *.
  pose proof (div_add_le (e - mb) (fold_right Z.add 0 (map (fun iv => snd iv - fst iv) l)) 32768 ltac:(lia)). lia.
Qed.

Lemma sec_page_in : forall st xs p,
  (forall mb e, In (mb, e) (secs st xs) -> 0 <= mb) -> sec_page st xs p -> In p (sec_pages (secs st xs)).
Proof.
  intros st xs p Hpos (mb & e & y & Hin & Hy & ->). unfold sec_pages. apply in_flat_map. exists (mb, e).
  split; [exact Hin|]. cbn [fst snd]. apply range_pages_spec; [| lia].
  unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by (specialize (Hpos mb e Hin); lia).
  pose proof (Z.div_pos mb (2 ^ 3) ltac:(specialize (Hpos mb e Hin); lia) ltac:(lia)). lia.
Qed.

                                                    
Lemma finvy_coarse : forall NA0 k st xs mo RNG A,
  (forall mb e, In (mb, e) (secs st xs) -> 0 <= mb < e /\ mb mod 4096 = 0 /\ e mod 4096 = 0) ->
  mok_finvy NA0 k st xs mo RNG A ->
  exists L, List.NoDup L /\ (forall p, A p -> In p L) /\
    Z.of_nat (length L) <= NA0 + shadow_pages_boundy st xs + 2 * k.
Proof.
  intros NA0 k st xs mo RNG A Hpl [_ (L & ND & HL & Hlen)].
  destruct (nodup_extend L (sec_pages (secs st xs)) ND) as (L' & ND' & Hlen' & HL').
  exists L'. split; [exact ND'|]. split.
  - intros p Hp. apply HL'. destruct (HL p Hp) as [H|H]; [left; exact H| right].
    apply (sec_page_in st xs p); [intros mb e Hin; specialize (Hpl mb e Hin); lia| exact H].
  - pose proof (sec_pages_length (secs st xs) Hpl) as SP.
    unfold shadow_pages_boundy, shadow_pages_boundx, sec_totalx.
    set (T := fold_right Z.add 0 (map (fun iv => snd iv - fst iv) (secs st xs))) in *.
    unfold page_size in *. rewrite !Z.div_div in * by lia. change (8 * 4096) with 32768 in *.
    pose proof (div_add_le (carved_total st + 8 * a_nres st) T 32768 ltac:(lia)). lia.
Qed.

                                                     
Lemma acct_of_inv : forall NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A,
  mok_kinvx B6 L6 B8 NL0 st xs mo -> mok_kext B6 L6 B8 N0 Y0 st xs mo -> mok_finvy NA0 k st xs mo RNG A ->
  NL0 + carved_total st + 8 * a_nres st + sec_totalx st xs + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo) ->
  NA0 + shadow_pages_boundy st xs + 2 * k <= Z.of_nat NMAX ->
  acct_ok NMAX RNG A mo.
Proof.
  intros NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A K X F H1 H2.
  pose proof (mk_nonlazy _ _ _ _ _ _ _ K) as NL.
  destruct (finvy_coarse NA0 k st xs mo RNG A
              ltac:(intros mb e Hin; destruct (mx_place _ _ _ _ _ _ _ _ X mb e Hin) as (P1 & P2 & P3 & _); lia) F)
    as (L & ND & HL & Hlen).
  split; [exact (my_fp _ _ _ _ _ _ _ F)|]. split; [| lia].
  exists L. split; [exact ND|]. split; [lia| exact HL].
Qed.

                                                        
Lemma space_ptr_apart : forall B6 L6 B8 NL0 N0 Y0 st xs mo,
  mok_kinvx B6 L6 B8 NL0 st xs mo -> mok_kext B6 L6 B8 N0 Y0 st xs mo ->
  B6 + L6 <= B8 \/ B8 + K_PTRARR_RESERVE <= B6.
Proof.
  intros B6 L6 B8 NL0 N0 Y0 st xs mo K X.
  destruct (mx_resv _ _ _ _ _ _ _ _ X) as (H6 & H8 & _ & _ & T6 & T8 & _).
  pose proof (alloc_top_room (m_vmmaps mo)) as TR. unfold two_pow_64, stack_max_size in TR.
  destruct (mk_space_in _ _ _ _ _ _ _ K) as [S1 S2]. destruct (mk_ptr_map _ _ _ _ _ _ _ K) as [P1 P2].
  pose proof (mk_space_map _ _ _ _ _ _ _ K) as M6.
  unfold K_SPACE_SIZE, K_PTRARR_RESERVE in *.
  assert (NE : (Z_to_bv 64 B6, Z_to_bv 64 L6) <> (Z_to_bv 64 B8, Z_to_bv 64 K_PTRARR_RESERVE)).
  { intros E. apply (f_equal (fun p : word * word => bv_unsigned (snd p))) in E. cbn beta in E. cbn [snd] in E. rewrite !unsigned_lit in E; unfold K_PTRARR_RESERVE in *; lia. }
  pose proof (mk_seps_In_disjoint _ _ _ (mx_seps _ _ _ _ _ _ _ _ X) M6 P1 NE) as D.
  unfold APS.iv_disjoint in D. cbn [fst snd] in D. rewrite !unsigned_lit in D; unfold K_PTRARR_RESERVE in *; lia.
Qed.
