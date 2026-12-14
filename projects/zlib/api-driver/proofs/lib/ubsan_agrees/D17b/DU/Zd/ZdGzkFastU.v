(*         (Part D, FG arm transfers,           item 2): the fast arm's SAFE reads no gzhead:
   fast_safe6u FBSAFE (set_gzhead ds g) f <-> fast_safe6u FBSAFE ds f, given the same for FBSAFE (FB6 at use), by
             's method; the fill, the hash insert, the flush, strip_inv / lm_ok6 / fw_wf and the tail state are
   deflate_slow's (ZdGzkSlowU). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import DeflSlow6_2_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require FillWin6uA DeflFast6u_M DeflFast6u_S.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdGzkSlowU ZdGzkHuffU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdGzkFastU () := KReplay.lz_vm "##csI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C47Corelib4Init5Logic8eq_ind_rC!tMs:set_gzhead!t&t@set_match_lengthC56Stdlib6ZArith6BinInt1Z3sub!tMt?ds!tL0K!vx+7Numbers7BinNums1Z02!sD=8positive03I!wc72eq00!u4t<set_strstart!t+g:!t+&BlkC!z2'fast_insert!wb<6to_na!sF=3ad!yQu;ds!us+I!w~?0K!wY;1!tcoGzSw0@gzsw_!th-!t0tA!t0$!xhs!t10H!u;%!xo6!t8sD!vM'!~a0!t4sE!vQ+!t5c4D17b3D6U!t-$Fast6u_M7fins_st!~Y29Datatypes4bool!~_Y!t@;l_condC<!sxZ2DU2Zd:ZdGzkFastU2Gz:gz_!s~'!u@;3fs!xth9!wf&Lz=longes!wb&!tG=snd!v~=prod!#6_p!yO$3gzPK!tCA!#3It=!zl$fst_pair!t,zsnd!t,~_gzP!t,x2B!t,$!yI1!|dl6st_lmf!#B=73iffI9!t8U3D6S@DeflSlow6_M_free9strip_inv!#CS-7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#@'$!#@%73and00!#=Q;2le!#=Ps<ds_lookahead!#>s<mul!#BPF!#BuG1!uW>t!#7>ndist_D!vQt;ds_sym_next!t't:!t'&endC!{Ilflush_ok6!v|m5fdisp!#Hr?1!{{5>!|]+_Prop@and_iff!|U>!}7,Freflexive_proper_proxy!sY?I!sY,!sc0!s\7!}f3=iff_R!s\'!t4??eq!t`1;!#>GeSlowU<gz_!#4M'!tQ?N!tw+_partial_app!vuH:respectful!sM-Program6Basics4impl!x<DIiff_!s&+!#5t/!#AQn<gz_!{7,!x6D;!xh'ity!#<PsA!#GZ&!#6A+!t1s!#L4+!#3yu!t0$?!t0/e!#FGv!#7/%!{~l7gz_fstP!txp8!tx&p!#5{kS8!sv$_ok!#7qk7tail_s!#U5=pow!sC=opp!#:Ps>ds_block_!#R`k6ZIface8Z_FINISH!#D48no!{ruC!{r'!uH/!zvl:gz_!x/'!y{n!sy$ok".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*          step 1 (    speed, proof-only;          ) *)
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.
  #[local] Hint Rewrite @ZdGzkSlowU.gz_fstP @ZdGzkSlowU.gz_sndP : gzsl.
  #[local] Hint Rewrite ZdGzkSlowU.gz_st_fill ZdGzkSlowU.gz_st_hash ZdGzkSlowU.gz_st_bflush ZdGzkSlowU.gz_tail_st : gzsw.

  (** *** readers *)
  Lemma gz_fdist : forall X, DeflFast6u_M.fdist (set_gzhead X g) = DeflFast6u_M.fdist X.
  Proof. intros X. unfold DeflFast6u_M.fdist. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_fdist_D : forall X, DeflFast6u_M.fdist_D (set_gzhead X g) = DeflFast6u_M.fdist_D X.
  Proof. intros X. unfold DeflFast6u_M.fdist_D. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_ins_cond : forall T, DeflFast6u_M.ins_cond (set_gzhead T g) = DeflFast6u_M.ins_cond T.
  Proof. intros T. unfold DeflFast6u_M.ins_cond. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_fl_cond : forall s hh, DeflFast6u_M.fl_cond (set_gzhead s g) hh = DeflFast6u_M.fl_cond s hh.
  Proof. intros s hh. unfold DeflFast6u_M.fl_cond. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_fdist gz_fdist_D gz_ins_cond gz_fl_cond : gzsw.

  (** *** state functions *)
  Lemma gz_fdist_st : forall X, DeflFast6u_M.fdist_st (set_gzhead X g) = set_gzhead (DeflFast6u_M.fdist_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  Lemma gz_fml0_st : forall T, DeflFast6u_M.fml0_st (set_gzhead T g) = set_gzhead (DeflFast6u_M.fml0_st T) g.
  Proof. intros T. destruct T; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  Lemma gz_fins_st : forall T, DeflFast6u_M.fins_st (set_gzhead T g) = set_gzhead (DeflFast6u_M.fins_st T) g.
  Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##1ap%1p'2g0000S10g001QS11Q!s1%oS12g003KS13f0g004mS14g005JS15Q12f0p,1gO2S16O1S17g006kS18g007IS19O1O2S1:O2!sM%!s}%7nS1;!s1%8HS1<g009fS1=g00;IS1>Q14Q!t+%1!s]%O1Q18Q!st%O1f0O2S1?g00;iS1@g00<FS1AQ1?!sN02Q12Q1<Q1=Q!sy'f1!sH/S1BO1Q13f1Q1BO2O2S1CQ1@Q1AQ1C!sq1!u['DO3i201dpB0120Q11g00=cS1EQ15f0O1Q1EQ!uQ$!tG/f0!tB/FO1!tg$!tE$F!t%'O2S1G!tK'G!u>3!tE$11z!tE$1Q!we$!sk$!uQ-0!uQ1HO1S1IQ13f0Q1HO2S1JO2S1K!u@'L!si$!ty&f0!tI%!sk1!tH&!ub+!tC'<Q1K!ty'LO1S1M!tG/N!xZ-!t/%f0!sn3E!sb$KO1S1O!vQ-!t&%CQ1@!vQ/!sv,!sk'1g00>A!t]4O!wx7PO2!t,'PQ1PO3eQ1Mg00>[Q!v''O6!sk$LQ1NO2g00@=!sA&Q1NO3O6!w,$I!t:$J!wt'g00A`!s<$!s9%!sM$7g00CJ!{y'O6Q13Q16Q1:!sV$E0!s@%Q1:!sU%!{i&FWS1QQ16!y-&Qf0O!{]'3ei221T!uk$2o").
Qed.
  Lemma gz_flit_st : forall X, DeflFast6u_M.flit_st (set_gzhead X g) = set_gzhead (DeflFast6u_M.flit_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  #[local] Hint Rewrite gz_fdist_st gz_fml0_st gz_fins_st gz_flit_st : gzsw.
  Lemma gz_fmatch_st : forall X, DeflFast6u_M.fmatch_st (set_gzhead X g) = set_gzhead (DeflFast6u_M.fmatch_st X) g.
  Proof.
    intros X. unfold DeflFast6u_M.fmatch_st. rewrite gz_fdist_st, gz_ins_cond.
    destruct (DeflFast6u_M.ins_cond (DeflFast6u_M.fdist_st X)); [apply gz_fins_st | apply gz_fml0_st].
  Qed.
  #[local] Hint Rewrite gz_fmatch_st : gzsw.
  Lemma gz_fdisp : forall X, DeflFast6u_M.fdisp (set_gzhead X g) = gzP g (DeflFast6u_M.fdisp X).
  Proof.
    intros X. unfold DeflFast6u_M.fdisp. rewrite gzsw_ds_match_length, gzsw_ds_sym_next, gzsw_ds_sym_end.
    destruct (3 <=? ds_match_length X); cbv beta iota; [rewrite gz_fmatch_st | rewrite gz_flit_st];
      rewrite gzsw_gzP_pair; reflexivity.
  Qed.
  Lemma gz_st_lmf : forall s hh, DeflFast6u_M.st_lmf (set_gzhead s g) hh = set_gzhead (DeflFast6u_M.st_lmf s hh) g.
  Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##:;p%1p'2g0000S10g00=cS11g001QS12g00GiS13g00HIS14f1f0O2S15Q!s:$7nS16Q13f0Q14f2f1O2S17O3i201bpB0120g00>AS18Q13Q15O2Q!sW$Q15Q15O3eQ14g001oS19f1p,1gO2S1:!t3%;g00I[!tA%O6!s_';!s_$Q12!s4$7!s+$6Q10!s/$0f0g003KS1<g00K3S1=!sA$1g00KPS1>Q19f3!t6'?f2O2S1@O3g00LlS1A!sS%Q1@O3O2S1BQ1?n010!s#$20000Q19!t7%Q14f3f2O2Q1<Q!t4'Q1>!s;%S1CO3Q!sv,C!sv%Df3!su1!tX%O3!vJ%!uE'!uH2!t02Q19f4!u9'Ef!t#$F!t<0FO3O2Q1E!u1:!sx4f4!sl%G!sl0G!u&%Hf4!u&9f0Q!y7$MIS1I!s[%O2S1Jg00MiS1KQ1!x?$!us$S1LQ1J!uM'!tK,f0!tA-f0!t@%M!tx$H!t6'i211p!v?$1Q1C!sm$!t=&!sv5Q!tE+f0O3S1N!uH0N!v6%9Q1M!u;/!sC%2!tP$!s|Bg00O>S1O!u#&2f1O4S1PO3S1Q!t90Q!uA%R!t<$!sp/PO3f0O2!uS,21z!uS$2!tQ$0f1!sP$!tQ%!se&f0!|h%S!s\,31d!s\$!{o%JQ!ta'Q!|K$4S1T!w6-!vo%<!}W%!yP'U!z4&!uqC!t#+9f!sb+Vf1O4!u?%Q!so+!u7&Q1:!u8-S!sF,3!sF'!tZ$1!u|,S1W!sX+f0!sW08!s?$W!#3=%0Q1WQ1WO3e!tq$:f0O2g00E0f!xa+O6!u1-T!~7$O^S1X!v<0O6!wp-!sK%Q=S1Y!sK4!{&,!x`'1!v|%Z!s[$R\!z''1!sX'!tJ+ZO3Q!tE'!sE,A!sE0Y!sE1!vd%!uq%!v>%n2001121000121123!sF$2!w{$!wp5L!z@0L!{S+D!w,'[!vX$@g00T;f3!x=&3!#6Y%0Q1BQ!sI&!w=%?!w=,?Q1?O3en011!~b$20100!tX$0Q14Q!y#$2f0O6i241E!s?$4!sb%g00U_S1\!wu&!t_$\!xl/O3ei252hh!uo$5i261s!s1$6o").
Qed.
  #[local] Hint Rewrite gz_fdisp gz_st_lmf : gzsw.
  Lemma gz_f_rest : forall s, DeflFast6u_M.f_rest (set_gzhead s g) = gzP g (DeflFast6u_M.f_rest s).
  Proof.
    intros s. unfold DeflFast6u_M.f_rest. cbv zeta. rewrite ZdGzkSlowU.gz_st_hash. autorewrite with gzsl.
    rewrite gz_st_lmf, gz_fdisp. autorewrite with gzsl. apply ZdGzkSlowU.gz_st_bflush.
  Qed.
  Lemma gz_f_body : forall s flush, DeflFast6u_M.f_body (set_gzhead s g) flush = gzP g (DeflFast6u_M.f_body s flush).
  Proof.
    intros s flush. unfold DeflFast6u_M.f_body. rewrite ZdGzkSlowU.gz_st_fill.
    destruct (st_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_f_rest. reflexivity.
  Qed.

  (** *** the Prop readers *)
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  Lemma gz_flush_ok6 : forall s last, flush_ok6 FBSAFE (set_gzhead s g) last <-> flush_ok6 FBSAFE s last.
  Proof. exact (ZdGzkSlowU.gz_flush_ok6 g FBSAFE FBgz). Qed.

  (* each callee's result is generalized before the rewrite base runs (           item 4) *)
  Lemma gz_fdisp_ok : forall ws X,
    DeflFast6u_S.fdisp_ok FBSAFE ws (set_gzhead X g) <-> DeflFast6u_S.fdisp_ok FBSAFE ws X.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##L%p%1p%2p'2g00=cS10g0000S11g00W0S12g00WIS13g001oS14f0p,1gO2S15O1Q13f0O1O2g00X^S16p-0Q!sZ$YXS17g00ZIS18Q13Q14f1!s`'9O1S1:Q18Q18g00ZdS1;g006kS1<g007IS1=O1g00[@S1>Q!sV%?O2Q1;Q1?g00\^S1@Q!sS$];S1AQ1=O1O1S1Bf2O2S1CO!s,$D!t1$;g00;iS1Eg00<FS1F!sw&GQ1<Q1Ag00]`S1HQ1HQ1A!s%1!s|$!s$%S1I!s1,JO2Q1CO2S1K!t1%!sq$H!tU+Lg005JS1M!t9&NO2!sN'MQ14f2!v$'OO1S1PQ1>Q!s1%Q!vi$^ES1Rg00^aS1S!s@$!ty%!s%@!tm+!s$1S1TO2O2pB1!xF$Ug007nS1VQ10Q!v1$`3S1W!tv&XQ1L!tP$aPS1Y!s;&ZO3S1[g00blS1\p,6FBSAFEg00K3S1]Q!yB$GiS1^g00d?S1_!u%$O3g00eOS1`O3!tL%O2!w]%a!v+&3f1O1Q1a!t@$emS1bQ1:!s=&f0Q1aQ1ag00f_S1c!yo+gR!s1+hHS1dO3S1eQ1aO4O6!s|/8!w_-=O1Q1>f1O1!yZ&!s2$Q!y='f!sQ'EQ1F!s@%!xO,g!sC'LQ1M!si'!x9&f2!t#%2!s<%RQ1S!s9%!w90hQ!w4'Q1W!t,%LO2Q1Y!st$3S1iQ!vu-Q!vp$Q1^Q1_!t#$3S1jQ1`O3S1k!vf/O2S1lQ1lg00i8!v2$lO2S1mO9i205lemmapB0120g00idp,1gf0!w0$1QS1ng00MI!t7%O2S1og00MiQ1^p,1gQ1_!~4$3S1pQ1oQ12!vw2!|f%!{a%UQ1[!u68f1O3!u-&q!u-1!tx$i211p!to$1Q1n!sY$4!ur0!tP&r!|9's!sA$!tYOf1Q!z;3!tK+21d!tK$2!sy$!u5/s!s[$!s:1r!s:$O2Q!#58&Q17!v2P4Q1j!u?%!ta-S1tO2S1uO2S1vO2S1wO!uUE!xr&S1xO2S1yO2S1zO2S1{!xJ$k;S1|p-0!s%%i231BpB1123!|@%l6!s?%!u8$2O4S1}!t%$b!tB+!|w&Q1e!s9&O4Q1wQ1{Q!s~-!sy+Q!sf,D!sb1DO4Q1vQ1z!s^CK!s^1KO4Q1uQ1y!s^CU!s^1UO4Q1tQ1x!s^;g00l]g00m;!ve$!sb/[O4!wt4!zG-!}\&~!x--!sU1~!s:$f0O;!s$'Q!}P$Q1mO9!}:+n6!y^&2!|b$n!~q$S!w<%0!{?,2!#4k7Q!#4g%QQ1@Q1Bf3O2S2!{:$S21!sS'EQ1F!#8|%JO2Q20O2S2!#4\'LQ1PO2S23!s7'MQ14f3!|m&24O1S25Q1>Q24O1O2S26Q1Rf!#4{0!#4x-!t8&LO2S27Q1Y!#8C%!~j92!~j'28!}E3!ul>!#6X';!s2&Q!uj'9!uj/!sd%!ui,:!ui-M!si'!#7Y&3!t#%3!#7Y,3!#7Y%S2;!u_7!t,%!#7Y%2!uZ$!u<'S2<!#73'2=O2i241z!x`$4!xP'Y!xP;!w~%!wf%!w[%26Q!tP,S2>!tS&27f0!tB-!vX+2=O2!t:1W!t:H!s~'1Ef0!uN:!t2>>!zpHf0!w}$f0!wx&!ua31;Q25f1O2!uh-Q!vk,!tF6F!uR<!xz,f0!xu,!t:2!xb,!t?KM!t?A!y|-!uc%8Q1;f1!t6Mg00oP!#44&d!t1&!#8F&!#?y$!#?b$hQ1iQ!#<22O4Q1Ng00CJ!#G}&O6Q1Gg00>[!s8/?g010>!s8/Xg011a!s8/Zg013C!s8/SQ19O1g014df1O1O6!#=?&!#=,$!|I$!#5x'pO3g016<!#>y$!#=R+O6Q1_Q15!so$7N!s;$6O2Q12g018dS2?!#=@/5O3Q!s90f0O3O2ei251X!tN$5i262ws!s2$6o").
Qed.
  Lemma gz_fhash_ok : forall ws s1,
    DeflFast6u_S.fhash_ok FBSAFE ws (set_gzhead s1 g) <-> DeflFast6u_S.fhash_ok FBSAFE ws s1.
  Proof.
    intros ws s1. unfold DeflFast6u_S.fhash_ok. rewrite ZdGzkSlowU.gz_strip_inv, ZdGzkSlowU.gz_st_hash.
    autorewrite with gzsl. rewrite gz_fl_cond, ZdGzkSlowU.gz_lm_ok6, gz_st_lmf, gz_fdisp_ok.
    destruct (st_hash s1) as [s2 hh]. cbn [fst snd]. autorewrite with gzsw. reflexivity.
  Qed.
  Lemma gz_fstep_ok : forall ws hs s flush,
    DeflFast6u_S.fstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> DeflFast6u_S.fstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold DeflFast6u_S.fstep_ok. rewrite ZdGzkSlowU.gz_st_fill. autorewrite with gzsl.
    rewrite ZdGzkSlowU.gz_fw_wf, ZdGzkHuffU.gz_BSI, gz_fhash_ok.
    destruct (st_fill s flush) as [s1 o]. cbn [fst snd]. autorewrite with gzsw. reflexivity.
  Qed.
  Lemma gz_floop_ok : forall ws hs fuel s flush,
    DeflFast6u_S.floop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> DeflFast6u_S.floop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !DeflFast6u_S.floop_ok_S, gz_fstep_ok, gz_f_body. autorewrite with gzsl.
    destruct (DeflFast6u_M.f_body s flush) as [s1 o]. cbn [fst snd].
    destruct o; try rewrite IH; reflexivity.
  Qed.
  Lemma gz_ftail_ok : forall s flush,
    DeflFast6u_S.ftail_ok FBSAFE (set_gzhead s g) flush <-> DeflFast6u_S.ftail_ok FBSAFE s flush.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##F1p%1p%2p'2g0000S10g00=cS11g001QS12Q!s9$1oS13g01:7S14f1O1p,1gO2S15!sF%W0S16g00ZIS17Q17g00ZdS18g00eOS19g00<FS1:Q13f2!sb';O1S1<O2g00^ES1=Q1<g01;HS1>g006kS1?g00];S1@g007IS1AO1O1S1BQ!s@%`S1CQ!s%,!sD$!sH%DO1O2S1EO2O2S1FQ!tc$Q18g01;eQ1>Q!sj$Q1@Q!sQ$!sS$GO1S1Hg01<BS1IQ!tm%JO2Q1=Q1JQ1G!ss%K!ss+Q!uN$`3S1L!sT&M!sT&MQ!tI'N!v'%7nS1OQ11f1g01=bS1PO3S1Qg00blS1Rp,6FBSAFEf1!te$AO1O3pB1000g01?6S1SQ1QO1S1TQ1SQ!sq$Q1LQ13f3!vl%O1Q19O3O1S1UQ!sw/2!s>$!sr%!s+%O2!s$%!u>/Q1:f2O1!u5&!s2$!u9+V!sO-HQ1I!sO-!s2$!v8&!su1L!sL-L!su-!sI$Q!tp/Q14f3O!un4S1WQ!ud1!sL%!u[$!sf34!s@&S1X!u`3S1Y!s,%ZO2i201dpB0120Q16!sk15!tO,!t+31!tl/!zm$X^S1[p-0Q!{[$YXS1\!uO$!z#%!y8%N!ua73!ud&!{i']!um5^!um$U!s^64!s^'!xA4S1_O2S1`O2S1aO2S1b!w0&!t_5WQ!sR%cO2S1dO2S1eO2S1fg00k;S1gp-0!s%%i211BpB1121!u]%l6!s?%!vY$6O4S1h!{C%emS1iQ1Fg00f_S1j!v7+gR!s1+hHS1kO3S1lQ1FO4S1mQ1bQ1eQ!t@-!t;+Q!t$$Q1i!u1$!sv&Q1lQ1KO4S1nQ1aQ1d!saCN!sa1NO4S1oQ1`Q1c!sF$^!v'$!sj9g00l]S1pg00m;S1q!x7$!st/QO4!wh62!xH,r!yf=2!yf/S1sf0O;Q1_!s%$!t2/_O4O6O;O;O;Q1ZQ1Zg00i8!sG$ZO2S1tO9i225lemma!{<$2g00n6S1u!zt32!{U79!{P:9O3O2Q!{F'Q1\Q1f!yc=!zj%!},0S1vO2S1wO2S1xO2S1yO2!wsCFQ1m!x}$y!y$Fn!xl$x!xoFo!x[$w!sPCW!w?1WO4!wS$v!s^=pQ1q!us$!s^/TO4!#4_,M!#78'z!w-1]!}v-Q!sC34!#5='S1{!sJ'!tTAz!tT1z!zY3r!xZ8!#9%&f0!yy%!z#/Q1tO9!yi%Q!yd-9O2Q12!#74%!s8$!tX%!y22!#8S%f0O2Q1=f0!#9@'|!yK-!vE&f!#7y+X!#:C8ZO2i231z!t]$3!tN':!tN2|!tN'Y!s\+!sW1I!sW2!#:t/!ty-!#:j%!sm3g00oP!w''k!u]/!tZ&!#;2%!tf&E!#;X1H!tO&!sL&!t[&!#;~7!sL,L!sr3!vO$0Q!#>{$}Q1s!y6'SQ1}O1!#;s/!#>P+Q!y^'!vx1O4Q1IQ13f!#4a'~O1g01?O!s8'O6Q1:Q!s=%0>[!s=/L!s=&11a!s=,!tv%4!sA'A4p,1gf1!sX%6g01BIS20!zC-~f0O3Q!s9-f1f0O3O2ei245flush!wD$4i251s!s1$5o").
Qed.

  (** *** the arm *)
  Theorem fast_safe6u_gz : forall ds f,
    DeflFast6u_S.fast_safe6u FBSAFE (set_gzhead ds g) f <-> DeflFast6u_S.fast_safe6u FBSAFE ds f.
  Proof.
    intros ds f. unfold DeflFast6u_S.fast_safe6u.
    rewrite gzsw_lz_fuel, gzsw_ds_w_size, gzsw_ds_hash_size, gz_floop_ok, gzsw_deflate_fast_loop.
    autorewrite with gzsl.
    destruct (deflate_fast_loop (lz_fuel ds) ds f) as [X [o|]]; cbn [fst snd]; [reflexivity|].
    rewrite gz_ftail_ok. reflexivity.
  Qed.
End Gz.
