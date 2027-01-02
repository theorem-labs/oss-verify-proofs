(*         (Part D, FG arm transfers,           item 2): the fast arm's SAFE reads no gzhead:
   fast_safe6u FBSAFE (set_gzhead ds g) f <-> fast_safe6u FBSAFE ds f, given the same for FBSAFE (FB6 at use), by
             's method; the fill, the hash insert, the flush, strip_inv / lm_ok6 / fw_wf and the tail state are
   deflate_slow's (ZdGzkSlowU). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_2_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA DeflFast6u_M DeflFast6u_S.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkSlowU ZdGzkHuffU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdGzkFastU () := KReplay.lz_vm "##{kI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C47Corelib4Init5Logic8eq_ind_rC!tRx:set_gzhead!t/y@set_match_lengthC56Stdlib6ZArith6BinInt1Z3sub!tRy?ds!tQ0K!w/+7Numbers7BinNums1Z02!sD=8positive03I!wr72eq00!u9y<set_strstart!t1l:!t1&BlkC!zK'fast_insert!wq<6to_na!sF=3ad!yez;ds!u}+I!x5?0K!wh;1!thtGzSw0@gzsw_!tm-!t5yA!t5$!x|x!t60H!uE%!y'6!t=xD!v\'!#31/!t9xE!v`+!t:h4D17b3D6U!t3$Fast6u_M7fins_st!#3-19Datatypes4bool!#34]!tE;l_condC<!s}_2DU2Zd:ZdGzkFastU2Gz:gz_!t''!uJ;3fs!y5m9!wz&Lz=longes!wv&!tL=snd!w5=prod!#7Cu!yh$3gzPK!tHA!#3{y=!{2$fst_pair!t2~_snd!t2~!t2%gzP!t2}2B!t2$!yb1!}4q6st_lmf!#CN73iffI9!t=Z3D6S@DeflSlow6_M_free9strip_inv!#Di-7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#A2$!#A073and00!#>N;2le!#>Mx<ds_lookahead!#?u<mul!#C\F!#D%G1!u\>t!#7usdist_D!v[y;ds_sym_next!t0y:!t0&endC!{bqflush_ok6!w8r5fdisp!#J??1!|A5>!|{+_Prop@and_iff!|s>!}U,Freflexive_proper_proxy!sY?I!sY,!sc0!s\7!~+3=iff_R!s\'!t4??eq!t`1;!#?:jSlowU<gz_!#4p'!tV?N!t|+_partial_app!vzH:respectful!sM-Program6Basics4impl!xADIiff_!s&+!#6?/!#BIs<gz_!{F,!x@D;!xr'ity!#=4xA!#Hk&!#6i+!t6x!#MY+!#4Dz!t5$?!t5/e!#GS{!#7a%!|Dq7gz_fstP!u&u8!u&&p!#6PpS8!s{$_ok!#8Pp7st_hash!#HF<bool01!tDq6lm!}K$!xCq9gz_!t#&!xEt;!xE'_ok!t+u9gz_!#Fs%!{NusndP!s}r:!t~%hash!{Mthash_ok!#Q9;6option00!#gtk!#`M,8loop_out00!|vufill!#iylFillWinModel5fw_wf!u&aU8RbWrap6u7rb_wrap!#FKx7ds!t+a!yO+:!uy&6uA3BSIK!yHC2!{lr8gz_!w?$!s~mHuffU6gz_BSI!#4sy!|n&!#>Rx<!#>R&!xP$!#3{wfill!#3{sste!#<Jutail_s!#lN=pow!sC=op!}8z>ds_block_!#iop6ZIface8Z_FINISH!#Z_8no!#EfyC!z:'!uR/!zAu!xC'!zAs!s~$ok".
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
  Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##1ap%1p'2g0000S10g001VS11Q!s1$24S12g003US13f0g005<S14g005YS15Q12f0p,1gO2S16O1S17g007?S18g007]S19O1O2S1:O2!sM%!s}%8BS1;!s1&\S1<g00:?S1=g00;gS1>Q14Q!t+%1!s]%O1Q18Q!st%O1f0O2S1?g00<GS1@g00<dS1AQ1?!sN02Q12Q1<Q1=Q!sy'f1!sH/S1BO1Q13f1Q1BO2O2S1CQ1@Q1AQ1C!sq1!u['DO3i201dpB0120Q11g00>FS1EQ15f0O1Q1EQ!uQ$!tG/f0!tB/FO1!tg$!tE$F!t%'O2S1G!tK'G!u>3!tE$11z!tE$1Q!we$!sk$!uQ-0!uQ1HO1S1IQ13f0Q1HO2S1JO2S1K!u@'L!si$!ty&f0!tI%!sk1!tH&!ub+!tC'<Q1K!ty'LO1S1M!tG/N!xZ-!t/%f0!sn3E!sb$KO1S1O!vQ-!t&%CQ1@!vQ/!sv,!sk'!w<$d!t]4O!wx7PO2!t,'PQ1PO3eQ1Mg00?>Q!v''O6!sk$LQ1NO2g00@e!sA&Q1NO3O6!w,$I!t:$J!wt'g00BM!s<$!s9%!sM$7g00D<!{y'O6Q13Q16Q1:!sV$Eg!s@%Q1:!sU%!{i&GSS1QQ16!y-&Qf0O!{]'3ei221T!uk$2o").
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
  Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##:;p%1p'2g0000S10g00>FS11g001VS12g00HjS13g00IJS14f1f0O2S15Q!s:$8BS16Q13f0Q14f2f1O2S17O3i201bpB012!sx$dS18Q13Q15O2Q!sW$Q15Q15O3eQ14g0024S19f1p,1gO2S1:!t3%;g00Ja!tA%O6!s_';!s_$Q12!s4$7!s+$6Q10!s/$0f0g003US1<g00L>S1=!sA$1g00L[S1>Q19f3!t6'?f2O2S1@O3g00N<S1A!sS%Q1@O3O2S1BQ1?n010!s#$20000Q19!t7%Q14f3f2O2Q1<Q!t4'Q1>!s;%S1CO3Q!sv,C!sv%Df3!su1!tX%O3!vJ%!uE'!uH2!t02Q19f4!u9'Ef!t#$F!t<0FO3O2Q1E!u1:!sx4f4!sl%G!sl0G!u&%Hf4!u&9f0Q!y7$NYS1I!s[%O2S1Jg00O9S1KQ1!x?$!us$S1LQ1J!uM'!tK,f0!tA-f0!t@%M!tx$H!t6'i211p!v?$1Q1C!sm$!t=&!sv5Q!tE+f0O3S1N!uH0N!v6%9Q1M!u;/!sC%2!tP$!s|Bg00PSS1O!u#&2f1O4S1PO3S1Q!t90Q!uA%R!t<$!sp/PO3f0O2!uS,21z!uS$2!tQ$0f1!sP$!tQ%!se&f0!|h%S!s\,31d!s\$!{o%JQ!ta'Q!|K$4S1T!w6-!vo%<!}W%!yP'U!z4&!uqC!t#+9f!sb+Vf1O4!u?%Q!so+!u7&Q1:!u8-S!sF,3!sF'!tZ$1!u|,S1W!sX+f0!sW08!s?$W!#3=%0Q1WQ1WO3e!tq$:f0O2g00Egf!xa+O6!u1-T!~7$Q3S1X!v<0O6!wp-!sK%RWS1Y!sK4!{&,!x`'1!v|%Z!s[$T;!z''1!sX'!tJ+ZO3Q!tE'!sE,A!sE0Y!sE1!vd%!uq%!v>%n2001121000121123!sF$2!w{$!wp5L!z@0L!{S+D!w,'[!vX$@g00U_f3!x=&3!#6Y%0Q1BQ!sI&!w=%?!w=,?Q1?O3en011!~b$20100!tX$0Q14Q!y#$2f0O6i241E!s?$4!sb%g00WHS1\!wu&!t_$\!xl/O3ei252hh!uo$5i261s!s1$6o").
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
    ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##L%p%1p%2p'2g00>FS10g0000S11g00X^S12g00Y7S13g0024S14f0p,1gO2S15O1Q13f0O1O2g00ZQS16p-0Q!sZ$[KS17g00\<S18Q13Q14f1!s`'9O1S1:Q18Q18g00\WS1;g007?S1<g007]S1=O1g00]3S1>Q!sV%?O2Q1;Q1?g00^VS1@Q!sS$_3S1AQ1=O1O1S1Bf2O2S1CO!s,$D!t1$;g00<GS1Eg00<dS1F!sw&GQ1<Q1Ag00_XS1HQ1HQ1A!s%1!s|$!s$%S1I!s1,JO2Q1CO2S1K!t1%!sq$H!tU+Lg005YS1M!t9&NO2!sN'MQ14f2!v$'OO1S1PQ1>Q!s1%Q!vi$`=S1Rg00`YS1S!s@$!ty%!s%@!tm+!s$1S1TO2O2pB1!xF$Ug008BS1VQ10Q!v1$b0S1W!tv&XQ1L!tP$cRS1Y!s;&ZO3S1[g00e3S1\p,6FBSAFEg00L>S1]Q!yB$HjS1^g00fKS1_!u%$O3g00g`S1`O3!tL%O2!w]%a!v+&3f1O1Q1a!t@$h>S1bQ1:!s=&f0Q1aQ1ag00i0S1c!yo+i!s1,jYS1dO3S1eQ1aO4O6!s|/8!w_-=O1Q1>f1O1!yZ&!s2$Q!y='f!sQ'EQ1F!s@%!xO,g!sC'LQ1M!si'!x9&f2!t#%2!s<%RQ1S!s9%!w90hQ!w4'Q1W!t,%LO2Q1Y!st$3S1iQ!vu-Q!vp$Q1^Q1_!t#$3S1jQ1`O3S1k!vf/O2S1lQ1lg00kI!v2$lO2S1mO9i205lemmapB0120g00l5p,1gf0!w0$1VS1ng00NY!t7%O2S1og00O9Q1^p,1gQ1_!~4$3S1pQ1oQ12!vw2!|f%!{a%UQ1[!u68f1O3!u-&q!u-1!tx$i211p!to$1Q1n!sY$4!ur0!tP&r!|9's!sA$!tYOf1Q!z;3!tK+21d!tK$2!sy$!u5/s!s[$!s:1r!s:$O2Q!#58&Q17!v2P4Q1j!u?%!ta-S1tO2S1uO2S1vO2S1wO!uUE!xr&S1xO2S1yO2S1zO2S1{!xJ$mQS1|p-0!s%%i231BpB1123!|@%nL!s?%!u8$2O4S1}!t%$b!tB+!|l&Q1e!s9&O4Q1wQ1{Q!s~-!sy+Q!sf,D!sb1DO4Q1vQ1z!s^CK!s^1KO4Q1uQ1y!s^CU!s^1UO4Q1tQ1x!s^;g00o3g00oQ!ve$!sb/[O4!wt4!zG-!}\&~!x--!sU1~!s:$f0O;!s$'Q!}P$Q1mO9!}:'10L!y^&2!|b$n!~q$S!w<%0!{?,2!#4k7Q!#4g%QQ1@Q1Bf3O2S2!{:$S21!sS'EQ1F!#8|%JO2Q20O2S2!#4\'LQ1PO2S23!s7'MQ14f3!|m&24O1S25Q1>Q24O1O2S26Q1Rf!#4{0!#4x-!t8&LO2S27Q1Y!#8C%!~j92!~j'28!}E3!ul>!#6X';!s2&Q!uj'9!uj/!sd%!ui,:!ui-M!si'!#7Y&3!t#%3!#7Y,3!#7Y%S2;!u_7!t,%!#7Y%2!uZ$!u<'S2<!#73'2=O2i241z!x`$4!xP'Y!xP;!w~%!wf%!w[%26Q!tP,S2>!tS&27f0!tB-!vX+2=O2!t:1W!t:H!s~'1Ef0!uN:!t2>>!zpHf0!w}$f0!wx&!ua31;Q25f1O2!uh-Q!vk,!tF6F!uR<!xz,f0!xu,!t:2!xb,!t?KM!t?A!y|-!uc%8Q1;f1!t6Mg011k!#44&d!t1&!#8F&!#?y$!#?b$hQ1iQ!#<22O4Q1Ng00D<!#G}&O6Q1Gg00?>!s8/?g012Y!s8/Xg014A!s8/Zg015h!s8/SQ19O1g017Nf1O1O6!#=?&!#=,$!|I$!#5x'pO3g018k!#>y$!#=R+O6Q1_Q15!so$:B!s;$6O2Q12g01;]S2?!#=@/5O3Q!s90f0O3O2ei251X!tN$5i262ws!s2$6o").
Qed.
  Lemma gz_fhash_ok : forall ws s1,
    DeflFast6u_S.fhash_ok FBSAFE ws (set_gzhead s1 g) <-> DeflFast6u_S.fhash_ok FBSAFE ws s1.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##U2p%1p%2p'2g00>FS10g0000S11g00X^S12g00Y7S13g0024S14f0p,1gO2S15O1Q13f0O1O2g00ZQS16p-0Q!sZ$[KS17g00\<S18Q13Q14f1!s`'9O1S1:Q18Q18g00\WS1;g007?S1<g007]S1=O1g00]3S1>Q!sV%?O2Q1;Q1?g00^VS1@Q!sS$_3S1AQ1=O1O1S1Bf2O2S1CO!s,$D!t1$;g00<GS1Eg00<dS1F!sw$Q1<Q1Ag00_XS1GQ1GQ1A!s%1!sy$!s$1S1HO2Q1CO2S1I!u3%8BS1Jg00HjS1Kg00IJS1Lg00L>S1MQ11Q10g01=5S1N!u?&OO3S1Pg00N<S1Q!sI%Q!s<%RO2g01>KS1SO3g01>kS1TQ!sn'Q1NQ14f2!ve'UO1S1VO3Q!sl,VO3O2pB1000g01;]S1Wp,6FBSAFEf2g00WHS1XQ1PQ1RO2O3O2!vH%YO2!vJ$3f1O1Q1Y!x@$h>S1ZQ1:!s=&f0Q1YQ1Yg00i0S1[!xZ+ic!s1+jYS1\O3S1]Q1YO4O6!s|/8!wU%!w@$=O1Q1>f1O1!xE&!s2$!vy$!tY&;Q1EQ1F!s=%!w='!s@$JQ1KQ1L!v6/!so$3S1^!v&-!s;+_O2Q1SO3S1`Q!vm1f2!sH%a!s]0!s;&b!vh'S1cQ!vf0Q1XQ1^Q1_O2S1dO3S1eO2S1f!vl'gQ1gg00kI!v6$!wr$hO9i205lemmapB0120g00l5p,1gf0!w4$1VS1ig00NYS1j!t[%O2S1kg00O9S1lQ1!}0$Q1N!}%$3S1mQ1kQ12!w%2!{[%I!vH8f0O3S1n!ud+!s6%o!v>&!v;/f1!yn-f1!ym,S1p!v'6nQ1oO2S1q!yi'O2!uo$i211p!uf$1Q1i!v~$!w/-!u>&r!s5$!u>OQ!v,0!xU$O3S1sf0!uA6!sS1!xK$O3f1!uG'!uD6!sn$!u@421z!u@$2!u@$1Q14!ya0!uC&t!}T'u!sA$!uLFf0Q!za+Q1Tf1Q!z9,!tk4!sS&!tk431d!tk$3!tk$!vK%tQ1rO2!s4$!tUCf0!vU,4Q1a!u;%!tW$S1v!vG<4Q1^!uf'w!tg&S1x!tj241b!tj$4!tV$TQ1u!tg&T!tr'O2Q!#92&Q17!tz>`Q!t\'S1yQ1xO2S1zO2S1{O2S1|O!u^?c!sV&}O2S1~O2S2!}/%mQS21p-0!s%%i251BpB1125!#5%$nL!s?%!tj$2O4S2!t3%Z!t6+!#5`%Q1]!s9&O4S23Q1|Q20Q!t%-!s|+Q!si,D!se1DO4S24Q1{Q1~!saCI!sa1IO4S25Q1zQ1}!sF$yQ1c!sj;g00o3g00oQ!vr$!sn/`O4!w`$!x>%!s1$!#5A$f0O;Q1x!s%$!sW/xO4O6O;O;O;Q1g!s%$hO9!#5;&1@@!}1%!xX$3!|J-X!xl'S26!y[&27!|CD!#711f0!{q2!{l'2!sN01Q27O3!s936O3!z8L!#8Q34Q1d!u,%O3S28O2S29O2S2:O2S2;!zH=fO2S2<O2S2=O2!xRC!sf%23Q2;Q2=!ycE24Q2:Q2<!yRE25Q29Q1f!sPCc!x[1cO4Q28Q1ef0!xa%!xc9AY!v~%2!#5p%Q1kQ!#:t&!xN,2!#>T8Q1UO1S2>O2Q1;Q2>Q1@Q1Bf3O2S2?O!#>^1!sS$!#>_$2?!sA&!#:@03Q!#:5$S2@!y>'!tL?f2!#?z,2O1Q!tB5!sa%!tA+!s~'O2f0!uY'!#;2$>f5O!ui16!tC6!#:T$;f0!u_&7O2S2A!u_54f!|6&!tL+A!sI&!#9@&2f!u1$!#9?%3f2!#9>77Q1X!sQ%!v5%B!v506!v5:6!v5-6O1!tK$O2S2C!v806!tj0!t%'S2D!}P&2!v9'F!v9;!sw-f0!sr6Q!sr,g011k!z['\!sm&5!u6:5!u6-!sJ$!w2$6O2S2E!tr%F!u@05!u@+EO2S2G!w/01!#?P-!vj%!w/66Q1X!sQ%!#4S+O4!x:&5!#5J&HO1S2Ig00?>!s;'O6Q1>Q!s@%Jg012Y!s@/2!u`?2J!|E&J!u/$!yZ/2I!uG,!uD/!#@U'g00PSS2K!#C|&f0O4S2LO3S2M!#C?+!s7%NO!#BH5!sa+2f1O4S2O!#Kc-2O!#Dt+!vE4Q2MQ2N!zP'P!zP0!u^&!wf%2GQ!sE'O2ei262hh!x|$6i272s!y0%7!w<%n2001121010121123122pB212!xx$X!#?o&g01C7!#?q'6O2!v2$!sB'0Ja!sB,!#Cx,mO3g018k!#:|$!#D1+O6!#Fb,!sK%DS!sK7NQ15O1g01Ej!#I}&!tK%2g01GDS2Q!#:K-15O3Q!s90!#;A$ei282s1!um$8i292ws!s2$9o").
Qed.
  Lemma gz_fstep_ok : forall ws hs s flush,
    DeflFast6u_S.fstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> DeflFast6u_S.fstep_ok FBSAFE ws hs s flush.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##YAp%1p%2p'2g00>FS10Q10g0000S11!s1%1VS12g00NYS13Q11g01H\S14g01I>S15O1O2S16g00O9S17Q14Q15O1p,1gg01J]S18f1f0O2S19O3S1:Q!sS$X^S1;g00\<S1<Q1<g00\WS1=g00g`S1>g00]3S1?g0024S1@f2p,1gO2S1AO1S1BO2S1CQ1=Q1Bg00^VS1Dg007?S1Eg00_3S1Fg007]S1GO1O1S1Hf4O2S1IO2O2S1J!tA%`=S1KQ1BQ1EQ!sW$_XS1LQ1LQ1F!s%1!sl$!s$1S1MO2S1N!sq$1L3S1Of5f4Q1@f3!t{'PO3!sE%MQS1Qg01N_S1RQ1P!sg%Sg01P=S1T!s8%2S1UO2pB1!wG$VQ!v8$!u[$>Q!v%$L>S1WQ11!w+'f0O3S1XO1S1YO2S1Z!sS$YQ!u]%g008BS1[!sT'g00N<S1\!sg2g01QNS1]!s7$O3S1^g01GDS1_p,6FBSAFEf5Q!tF1!sN$`O3!tz%O2O2O2!t}2f2!uH%a!s8$!s5$!tf&!sL$K!s:+M!s8&!v\$f3O3S1b!s7$QQ1Rf3O1O1Q1T!s/$2!v<'!t:2!tl1Q18f2f!tK$cO3S1dO1S1eO2!sU$e!tS+!v6+Q!v10Q1cO3Q!v,-fQ!v$>Q18f3f!yj$gO3S1h!v2'S1i!v5%S1jO2i201ppB0120Q12!tG;9O3!s3,;!uW$J!s+$V!ufB!},0!u7$O3O1S1k!uk&k!uk5f0!uZ/l!uZA!t-2g!t-$!xk2!u\$11o!u\$1!u\$1Q1@!sq3!~c$m!|-'n!sB$!ua?f0O1!u<&!s2$!u@+!w]2f1!t_821d!t_$2!t4$Of3f2Q1@f1!tO'oO3!s=&f1O3!|B$ZQS1pp-0Q1;g00[KS1q!wQ@@Q1d!su'rO1S1s!t~&s!tz&S1t!t}4!s]$h!s]%!yI,uO2S1vO2S1w!{{&!tC%N!s+$bQ!~}/xQ!sP%yO2S1zg00mQS1{p-0!s%%i231BpB1123!u?%nL!s?%!v#$;O4S1|!#5[$h>S1}Q1Jg00i0S1~!uq+ic!s1+jYS20O3S21Q1JO4S22Q1wQ1yQ1}!v1$xQ!tI-!tD+Q1|g00o3S23g00oQS24!uB$!t1&Q21Q1NO4S25!uV$Of4f3Q1AO3S26!s8$QQ1RQ1AO1O1S27Q1T!s3$S28O2S29!#3>'4!}9$3S2:Q29O2S2;Q1}Q26Q2:f0Q29Q29!tC029O4O6O;Q1v!s%$!t^/vO4S2<!sD%jQ1jg00kI!sF$jO2S2=O9i245lemma!yo$4g01R0p,1g!y[&4!uo$TQ1o!#4f$1!z~%!yh&Q1qQ1z!xI7<Q1S!#5>3S2>!xU%2?O2S2@!w,;!se$}Q1JQ22Q1yQ2?!s5$xQ2>!sY<23Q!wV%25Q2!}9$2:!s+$7Q1T!#7d%2AO2!tBB2:!vz1:O4!w9$A!s^C7!s^17O4Q28!tI&f0O;O;!wh+!wW/Q2=O9!wA+SH!wA$!w%$;!|q03Q1nO3!s93mO3!wT22@!wT,2>!s2$tQ1iO2S2BO2S2C!uxD!w<%2?Q2C!ujC>!uj1>O4!uU$B!t0Ct!zc1tO4Q1uQ1i!xKCf!s^1fO4!v/04Q1r!vB24Q1dO3!wF'!w;9T^!vi%2Q19Q16Q13!#81/!#7u$!#5y-PO1S2D!#5m$2DQ1DQ1Hf5O2S2E!#>O,2D!#>K-6f5f4O3S2F!s7$!~i%@f4!#62%!#>T%4!#>T?@Q1X!sV'S2G!tO&GQ!tE'^!uq06Q!#@a+S2HO!#@d73!#:,,3O1Q!u80!s:&!u<'!u1-!tw$!u$=!#C?&!st&!tK'O2f0!vy02Q10Q1?f6O1!s0$!w10f0!th$f0!w#&9O2S2!#9x$2!#3s$Kf0!w%/:f9f8O3S2K!w%08!w%18!u#%S2L!u&1!#HM%Q2!#?A31!#?A+!w#0:f!#>t'S2M!v~97!v~-7O1!t+&S2N!w%,7!w%&S2O!w+$!u4,!tz$!u'/!u$1!#Ea-!u+&2!sn$P!t2%QO2i251z!{O$5!w4,1!w4/!tX%2OQ!v-/2JQ!uG+2QO2!sh1R!wv1!sh+!u3-f!u-8!tg%!sx-g011k!~/'!{V3f6!vZ-!t@$!xu$8O2S2R!uX%S!vd,6O!#HJ/9f8f7O3S2T!vl,7!vl'7!#:20U!tG31!tG-1O1Q!t=%Q!#E,19f2!#C&0O4!z0&6!#Av%2VO1g01V<!s8'O6!}~$o!s=$2YS2W!#CA&!s@%2VO1S2XQ2W!sX/!#4/02X!~V&X!tf+!#3u$X!}_,!uk,Q1@f7!{g17!#3jB!#F`-g00PSS2Y!#MD/f0O4S2ZO3S2[!#4>+\!tf&\!tf+!#KY:2Z!#KY-!vs1!#H/1!tH12f1O4!#Hz+S2]O!}++!x{%!x;4Q2[O1S2^!tk&^!tk'!sa'O2e!#IY$i262s1!s2$6!#U9$n2001120010121122121pB212!#Hb'!#J&0:O3g018k!#Jt$!#J@,O6!#M12!sQ%DS!sQ88Q1of0O2g01W_!#>N$f0!sA%;g01Y9S2!#>D-f2!sV%5Q!s=2!s]$5O2ei275flush!uT$7i281s!s1$8i292h!s2%9i2:2w!s2%:o").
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
    ltac2:(KReplay.run1z (kr_t_ZdGzkFastU ()) [] "##F1p%1p%2p'2g0000S10g00>FS11g001VS12Q!s9$24S13g01ZQS14f1O1p,1gO2S15!sF%X^S16g00\<S17Q17g00\WS18g00g`S19g00<dS1:Q13f2!sb';O1S1<O2g00`=S1=Q1<g01[gS1>g007?S1?g00_3S1@g007]S1AO1O1S1BQ!s@%XS1CQ!s%,!sD$!sH%DO1O2S1EO2O2S1FQ!tc$Q18g01\DQ1>Q!sj$Q1@Q!sQ$!sS$GO1S1Hg01\aS1IQ!tm%JO2Q1=Q1JQ1G!ss%K!ss+Q!uN$b0S1L!sT&M!sT&MQ!tI'N!v'%8BS1OQ11f1g01^FS1PO3S1Qg00e3S1Rp,6FBSAFEf1!te$AO1O3pB1000g01__S1SQ1QO1S1TQ1SQ!sq$Q1LQ13f3!vl%O1Q19O3O1S1UQ!sw/2!s>$!sr%!s+%O2!s$%!u>/Q1:f2O1!u5&!s2$!u9+V!sO-HQ1I!sO-!s2$!v8&!su1L!sL-L!su-!sI$Q!tp/Q14f3O!un4S1WQ!ud1!sL%!u[$!sf34!s@&S1X!u`3S1Y!s,%ZO2i201dpB0120Q16!sk15!tO,!t+31!tl/!zm$ZQS1[p-0Q!{[$[KS1\!uO$!z#%!y8%N!ua73!ud&!{i']!um5^!um$U!s^64!s^'!xA4S1_O2S1`O2S1aO2S1b!w0&!t_5WQ!sR%cO2S1dO2S1eO2S1fg00mQS1gp-0!s%%i211BpB1121!u]%nL!s?%!vY$6O4S1h!{C%h>S1iQ1Fg00i0S1j!v7+ic!s1+jYS1kO3S1lQ1FO4S1mQ1bQ1eQ!t@-!t;+Q!t$$Q1i!u1$!sv&Q1lQ1KO4S1nQ1aQ1d!saCN!sa1NO4S1oQ1`Q1c!sF$^!v'$!sj9g00o3S1pg00oQS1q!x7$!st/QO4!wh62!xH,r!yf=2!yf/S1sf0O;Q1_!s%$!t2/_O4O6O;O;O;Q1ZQ1Zg00kI!sG$ZO2S1tO9i225lemma!{<$2g010LS1u!zt32!{U79!{P:9O3O2Q!{F'Q1\Q1f!yc=!zj%!},0S1vO2S1wO2S1xO2S1yO2!wsCFQ1m!x}$y!y$Fn!xl$x!xoFo!x[$w!sPCW!w?1WO4!wS$v!s^=pQ1q!us$!s^/TO4!#4_,M!#78'z!w-1]!}v-Q!sC34!#5='S1{!sJ'!tTAz!tT1z!zY3r!xZ8!#9%&f0!yy%!z#/Q1tO9!yi%Q!yd-9O2Q12!#74%!s8$!tX%!y22!#8S%f0O2Q1=f0!#9@'|!yK-!vE&f!#7y+X!#:C8ZO2i231z!t]$3!tN':!tN2|!tN'Y!s\+!sW1I!sW2!#:t/!ty-!#:j%!sm3g011k!w''k!u]/!tZ&!#;2%!tf&E!#;X1H!tO&!sL&!t[&!#;~7!sL,L!sr3!vO$0Q!#>{$}Q1s!y6'SQ1}O1!#;s/!#>P+Q!y^'!vx1O4Q1IQ13f!#4a'~O1g01`8!s8'O6Q1:Q!s=%0?>!s=/L!s=&14A!s=,!tv%4!sA'abp,1gf1!sX%6g01c<S20!zC-~f0O3Q!s9-f1f0O3O2ei245flush!wD$4i251s!s1$5o").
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
