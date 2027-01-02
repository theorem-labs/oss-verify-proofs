(*         (Part D, FG arm transfers,           item 2): the huff arm's SAFE reads no gzhead:
   huff_safe6u FBSAFE (set_gzhead ds g) f <-> huff_safe6u FBSAFE ds f, given the same for FBSAFE (FB6 at use), by
             's method (ZdGzkSlowU): the state functions commute with set_gzhead (gzsolve3, or by cases on the fill
   for the body), the Prop readers are iffs, the loop by induction on its fuel; each callee's result is generalized and
   each state `if` cased BEFORE the rewrite base runs. flush_ok6 / fw_wf come from ZdGzkSlowU. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA DeflHuff6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkSlowU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdGzkHuffU () := KReplay.lz_vm "##g'I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C47Corelib4Init5Logic8eq_ind_rC!tRx:set_gzhead!t/\4D17b3D6U!t$$Huff6u_M5hlit0I!uJ72eq00!uFy=set_looka!uI`!t2@<set_strstartC56Stdlib6ZArith6BinInt1Z3ad!tNz;ds!tM+K!v~+7Numbers7BinNums1Z02!sD=8positive03!u8=sub!v`zds!wk,I!u9?0K!yW;1!titGzSw0Bgzsw_!y\~!t7'@!t7$!x9-!t5yA!uF+!t6~!t6+!xF/C<!#3V^2DU2Zd:ZdGzkHuffU2Gz8gz_hlit0!#4Yq7hlit_st!#4[19Datatypes4bool00!|8=eqb!}@@1!t%=prod00!sF<6option00!#9zk:!w}&Blk8loop_out!#75m9!t,&Lz;fill_windowK!uvA1K!uvC1K!uv~t03K!uvvblock!#=t%!u6~out!#89-!v_:2!~Vy3gzP!#5w~!yZ-!t5y=!t5$gzP_pair!#3`q6h!u7$!#C`73iff!#AU73and!#3s=2le!#47<mul!#>3F2!#@$}ym_next!tUG1!tUy>ds_lit_bufsize!t3y:!ub&end!wq>!#DN=p!{8n6ZIface7arr_get!uhy9ds!}@{!t-$?ds_dyn_ltree_fcC9!t4Z3D6S@DeflSlow6_M_free9flush_ok6!}D,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!{H%!t9?NReflexive_partial_app!t:>!sa,:respectful!sM5>!sM+_Prop@and_iff!t#HFr!tb,roper_proxy!sY?I!sY,!sc0!s\7!vL3=iff_!u}+!sV-Program6Basics4imp!u_EIiff_!s&+!w}A!u5,?eq!ua1!#F4s<gz_!z:,!~Pr3arr!w-E;!w`'ity!#<4x>!#Iu&!#=A~D!t3'!#3+/!t9xC!#L='!#9>}!#On1!#<#%!t5y?!t5/en!#N\u:!#N\%_st!#A|q!#N^$ok!#=_yset_inse!#Zk>opp!#@:|!#JF'!#TKm!~~&8Z_FINISH!#EY8not!|N~_!uRz!{?6!x2-!z:q8htail_ok".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*          step 1 (    speed, proof-only;          ) *)
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.
  #[local] Hint Rewrite @ZdGzkSlowU.gz_fstP @ZdGzkSlowU.gz_sndP : gzsl.

  (** *** state functions *)
  Lemma gz_hlit0 : forall X, DeflHuff6u_M.hlit0 (set_gzhead X g) = set_gzhead (DeflHuff6u_M.hlit0 X) g.
  Proof. intros X. destruct X; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  #[local] Hint Rewrite gz_hlit0 : gzsw.
  Lemma gz_hlit_st : forall X, DeflHuff6u_M.hlit_st (set_gzhead X g) = set_gzhead (DeflHuff6u_M.hlit_st X) g.
  Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkHuffU ()) [] "##0Qp%1p'2g0000S10g001VS11Q!s1$24S12g003US13f0O1p,1gO2S14!sF%4jS15!s1%5DS16g006hS17f0g008KS18g008hS19Q12f!sd+:O1g00:JS1;g00:hS1<O1O2S1=O2g00;MS1>g00;jS1?Q1:O1Q1;Q!sJ%O2Q12Q16Q17Q13f1O1Q18Q19!s0%!sL/>Q1?!s<1S1@O2!tR'AO3i201dpB0120Q11g00=MS1BQ1?f0O1Q1BQ!uR$!t;'2!t>&!sg%Q1=!t3$f0!tD1!s}$11z!s}$1Q!vg$!sb$!t}$0!t}'Q12f0!tY'CO1S1D!tv/E!tv'!sd$!tT&f0Q1@!t2&!u++!tu$9!u#52!v?0!tt1!t%'!ss0!tz/6!t}3!s0%!sh,S1F!w#&!s?0S1G!w#,H!u2+f0!u&-g00=k!sA$HO2!u#'HQ1HO3e!u0'F!tp'G!x~$>E!s9&Q1GO3O6Q1Dg00?n!v`'O!t~%4Q1E!sV$AUQ!zl,Q1E!sZ%?Q1C!z6$C=!s_/3!s='Def0O1O6Q!{8'F@S1I!sD$!tc$I!{f,O3ei221X!uH$2o").
Qed.
  #[local] Hint Rewrite gz_hlit_st : gzsw.
  Lemma gz_h_fill : forall s flush, DeflHuff6u_M.h_fill (set_gzhead s g) flush = gzP g (DeflHuff6u_M.h_fill s flush).
  Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkHuffU ()) [] "##E~p%1p'2g0000S10g00=MS11g001VS12Q!s1$;jS13f1O1!s5%4jS14g00GWS15g00H7S16f0g00HTS17O2S18Q16Q13f2O1Q!s8%9O3i201zpB012!t6$kS1:Q15!sP&1!sP+;O2Q14!s@$;Q1;O3eQ13g0024S1<f1p,1gO2S1=O1S1>g00C=S1?!s>'O6!sb'6Q1>!sx$!sj$Q12!s<$9!s+$4g00I2Q!uf$IRS1@g00J4S1AO1O2S1B!sK$Bf0!s-%!tp%g00KSS1CQ1<f3!tS'DO1S1E!u1+Fg00M2S1GQ10Q1@Q1AO1Q1Eg00MRS1HQ1A!sx$AQ16f2!sZ$g00N4S1Ig00OSS1JO1g00Q4S1Kn010!s#$20000O2S1LO4Q!t%6RSS1M!s6$O4!s[1S1N!sW3DQ!sR+S1O!sU1g00S5S1P!sT'p,1g!ux/f3!u_&!s;/Q1Cf3O1O1S1Q!u|&R!tC3!sH$Q!u67!s@&!u5;S!sV1f3!u4/T!v@23O3i211b!yx$1!xY'5!x~$!x@8Q!x;%4!x;'UO1S1V!x;+W!t{3VQ!x123!v+&IQ1JO1Q!wz7X!uj5V!uf;!sO3U!ud/Y!sR3!wm6!uU4f4O!|f,Z!wC54O1Q!tq7!s@&!tuGf4!sN;O3O3f0!}/$0Q1<!x[&!w3'[!s<$!}a+3f0!ys+ZO3i221d!x7$2!sg$1Q1Q!s+$!sW%8!sK$!#3Q$Q!#3L%R!#3=+RQ1R!#3=$Q1[O1Q1?!tK0O6!|G%TOS1\!~&'!#3?+F!sd$!#37&Z!yY6!vK2Q1<f5!sl&1S1]!y=34!y=E^O4S1_!t$3]!xo/`!xoF!xg,5!xg+!xJ55O1Q!t@%a!sC:!tD,b!xB5!|n'!v8%!v;G6!v;,c!v;35!v;Ed!z_5c!z[=!{~:!u^36O1Q1dO4S1e!sC:!u{,f!{?D5!{?,g!{?'B!|720!t>$!to4e!vr+!{Q%!s]2Q1g!ws&h!sB$!t#5!tQ&6!tQ,i!t8$f0O3i231p!t'$3!|6$BQ1h!|6&BQ1hQ1h!|6$!ta2aO3S1jg00V6S1k!sB1!yU,O6!z`$\!{b'S1l!|S&BQ1_Q1j!t%$!vC%!v3?!w-'!tU4f!v8F!wk,m!v=<i!sM,f0!sx&!v,+m!v,,mQ1m!v,7bO3S1nQ!v$:!t%'!v,&!uz-`Q1nO3en0112101020101pB2!|L$Wf0O6i241E!s8$4!s['N!tM4SO3!vh'BQ1O!u]-Y!uE5O!uE,OQ1O!uE7TO3S1o!uE2!#<I-!u8,OQ1o!u8<!#3q$<f2!~<'!~$$f0O6!uH/g00WZS1pQ1=f0O2!t\4pf1f0O2!uZ$i255flush!uJ$5i261s!s1$6o").
Qed.
  (* by hand: gzsolve3 took over 15 s here (flush_block over hlit_st) *)
  Lemma gz_h_lit : forall s, DeflHuff6u_M.h_lit (set_gzhead s g) = gzP g (DeflHuff6u_M.h_lit s).
  Proof.
    intros s. unfold DeflHuff6u_M.h_lit. rewrite gzsw_ds_sym_next, gzsw_ds_sym_end, gz_hlit_st, gzsw_flush_block.
    destruct (ds_sym_next s + 3 =? ds_sym_end s); [| reflexivity].
    autorewrite with gzsl. generalize (flush_block (DeflHuff6u_M.hlit_st s) 0); intros [s1 [bs|]]; reflexivity.
  Qed.
  Lemma gz_h_body : forall s flush, DeflHuff6u_M.h_body (set_gzhead s g) flush = gzP g (DeflHuff6u_M.h_body s flush).
  Proof.
    intros s flush. unfold DeflHuff6u_M.h_body. rewrite gz_h_fill.
    destruct (DeflHuff6u_M.h_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_h_lit. reflexivity.
  Qed.

  Lemma gz_BSI : forall s, FillWin6uA.BSI (set_gzhead s g) <-> FillWin6uA.BSI s.
  Proof. intros s. unfold FillWin6uA.BSI. autorewrite with gzsw. reflexivity. Qed.

  (** *** the Prop readers *)
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  Lemma gz_flush_ok6 : forall s last, flush_ok6 FBSAFE (set_gzhead s g) last <-> flush_ok6 FBSAFE s last.
  Proof. exact (ZdGzkSlowU.gz_flush_ok6 g FBSAFE FBgz). Qed.

  Lemma gz_hlit_ok : forall ws s,
    DeflHuff6u_M.hlit_ok FBSAFE ws (set_gzhead s g) <-> DeflHuff6u_M.hlit_ok FBSAFE ws s.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZdGzkHuffU ()) [] "##V1p%1p%2p'2g00=MS10g0000S11g001VS12Q!s1$24S13g00F@S14f0O1p,1gO2S15!sF%Y0S16g00YIS17g00YdS18g00HTS19g008hS1:Q13f!s_+;O1S1<O2S1=Q17Q!sT$:JS1>g00:hS1?O1g00;jS1@Q!sS%AO2S1B!sS+8KS1CQ1<Q1AO2g00Z@S1DQ!sf$Z]S1EQ1?O1O1S1Ff2O2S1GO2S1H!se%Q!tc$[BS1I!t'&JO2S1K!sD'CQ1J!sq%\dS1L!sq+MO2S1NQ1DQ1Mg00]IS1O!sg&PO!t4$Q!si$!t2,^nS1R!sI&S!tv$`OS1TQ1Sg00`kQ1FQ1>Q1EQ1L!s+$!u,,UO1!s$$2S1V!t&%W!t#$0!t,+f0O2S1XQ1Tf0!tb$Ff3O2S1Y!sU%Z!tV/aHS1[Q!xM$b`S1\Q13f3!wR']O1f1O3S1^O2Q1TQ1^!tc'!s%2UO1S1_!tg&!tt$`O1S1aO2O2pB1000i201jpB1120S1b!u#-!tu'>!u`'L!s%-!sy-!uj%O2S1c!u6+Q!u1'd@S1dQ!t~,e!t~&e!t~:!s%%`!t+2!u/$f!u&/11i!u&$1S1gg004jS1h!u/$NQ1SO3S1ig00efS1jp,6FBSAFEf1Q19O3S1k!sk%O2!s$1!u3-:f!uJ$S1l!s;'>!xT$Q1@!s@'m!z8-!sU$!sB+Q!zw%n!sv-I!s\'o!s\-!s;$Q!z`%p!z`%Q1Of!vl+q!zW/Q1R!t+'T!s2&Q!y|'r!w{'Z!wF2Q1\f3!w@'s!sb&sQ!xl/!xg't!sj'!x23Q1d!sj,u!sj&uQ!wT/!wO'vQ!wJ&p!t|'3S1wQ!wI-Q14f2O!wN'x!wN9S1yO2i221dpB0122Q16!sj15!sf$!s~30!s~&!}i$g>p-0Q16g00h8!uH$!#4b$!#4;$!#3Z$!#3B$!~]%!}_%!{d%gQ1i!t'13!u-&!}4%!t4$!u1%S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2S2!yq'!tPS!v=&S23O2S24O2S25O2S26O2S27O2S28O2S29O2S2:!ul$hiS2;p-0!s%%i231B!wb$3!v$%id!s?%!vo$6O4S2<Q17g00jKS2=Q1=g00k=S2!vZ,l0!s1,fS2?O3S2@Q1=O4Q22Q2:Q!t=-!t8+Q!s}$Q2=Q1BQ!ss'Q2@Q1BO4Q21Q29!s^CH!s^1HO4Q20Q28!s^CK!s^1KO4Q1~Q27!s^CQ!s^1QO4Q1}Q26!s^CW!s^1WO4Q1|Q25!s^Cb!s^1bO4Q1{Q24!s^Cg!s^1gO4Q1zQ23!s^;g00mVg00n4Q1i!sb1iO4!{K61!{K0!|q31!|q&f0O;!s$3Q1yQ1yg00no!t4$yO2O9i245lemma!~$$4g00o[!}b-2Q11Q12Q10!#5%'!z[%!#7/+Q13f2!#;<%2AO1S2BO2S2C!sJ'!#7>'Q!sD%DO2S2E!sD'CQ2BQ2DO2Q1YO2S2F!t%-I!sX&G!#8H+CQ2G!#77$2H!#77'!sM$O2S2I!sO&!#;a,V!#9-'!#;y0DQ1Ff4!#4}%2J!tD-!#7=%Q13f4!uM'K!#6]%2L!#6]$2L!#7I62M!t7'!#7I5Q!sk,N!sk&N!#7J62O!#7J%2Hf0!xO1f!xb%S2P!#;eE2!v1%Q!wM4!s@'R!vr,!sU%!sB+!wQ&S!wQ/!s\'T!s\-!s;$!wT&U!#;e+2!#;e%2V!wS'!#;e&2!#;e,2!#;e+2!#Bc&!wN7f4!vU'X!vU&X!wB6!w?>!sg,Y!sg&Y!w>6!w;'U!tv'3Q!w,'S2ZO2S2[!w31S2\O2i251z!|H$5!|4'I!|41!{n%!{V%!{C&X!va+f0!v\&]Q!zz'!v&%!y`%!xy,]!td5O!xk32\O2!tY1O!tYC!x<+!x,'f!s}$!tV62Z!t>Ag011:S2^Q1d!tC$2^!tCB!y3%!t4/!x,7f2!x$%_O2S2`!x'$_!x'7!tm:i261!#5/$6!v2'@!v27!|-,f0!#3r/B!s6%Y!v2&!u07!y-,S2aO!wQ;:!#6:1!xr$!}9-f0!}41Q!sr:2^Q1\!w$2Q!sr,!}j%!tv5!|j+!vc,!|Q5!{H3!tI,6g012N!#:9&?!sx$!#HF$!#H2$!#Go$!#G`$!#G:$!#Fo$!#F1$vQ1wQ!#II:O4Q1\Q1;O1g013<!#R&&O6Q1<g00?n!s8/Ag00C=!s8/d!sa'4a!s=/Pg016L!s8/Jg0186!s8/Sg019]!s8,i271Y!ue$7!#;G%!wT%4Q13f0!#8X&b!t<$;C!sF$6Q16g01<`S2c!#L3-2bO3Q!s90f0O3O2ei281s!t2$8i292w!s2%9o").
Qed.
  Lemma gz_hstep_ok : forall ws hs s flush,
    DeflHuff6u_M.hstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> DeflHuff6u_M.hstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold DeflHuff6u_M.hstep_ok. rewrite gz_h_fill. autorewrite with gzsl.
    rewrite ZdGzkSlowU.gz_fw_wf, gz_BSI, gz_hlit_ok.
    destruct (DeflHuff6u_M.h_fill s flush) as [s1 o]. cbn [fst snd]. autorewrite with gzsw. reflexivity.
  Qed.
  Lemma gz_hloop_ok : forall ws hs fuel s flush,
    DeflHuff6u_M.hloop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> DeflHuff6u_M.hloop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !DeflHuff6u_M.hloop_ok_S, gz_hstep_ok, gz_h_body. autorewrite with gzsl.
    destruct (DeflHuff6u_M.h_body s flush) as [s1 o]. cbn [fst snd].
    destruct o; try rewrite IH; reflexivity.
  Qed.
  Lemma gz_htail_ok : forall s flush,
    DeflHuff6u_M.htail_ok FBSAFE (set_gzhead s g) flush <-> DeflHuff6u_M.htail_ok FBSAFE s flush.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZdGzkHuffU ()) [] "##N'p%1p%2p'2g0000S10g00=MS11g001VS12Q!s9$24S13g01>7S14f1g00HTS15O2S16p,1gO2S17!sQ%Y0S18g00YIS19Q19g00YdS1:Q15g008hS1;f0O1O2g00`OS1<Q!s7%g00`kS1=g00:JS1>g00Z]S1?g00:hS1@O1O1S1AQ!s@$\dS1BQ!s%,!sD$!sH%CO1O2S1DO2O2Q!tP$Q1:g01?XQ1=Q!sg$Q1?Q!sN$!sP$EO1S1Fg01@5S1G!tj%Q1<Q!s2%Q1E!sp0!u=%[BS1H!sQ-!s2$Q!tC+g004jS1IQ11f1g01AZS1JO3S1Kg00efS1Lp,6FBSAFEf1!t_$@O1O3pB1000g01C3S1MQ1KO1S1NQ1MQ!sq$Q1Hf1O1Q15O3O1Q!sk/2!s;$!sf%!s+%O2!s$%S1O!u2/Q1;Q14!sV%2S1PO1S1Q!u;&QQ!vT2Q1FQ1GQ!sL%R!sL&R!v06Q1H!sL&S!sL&S!sr/K!tz/Q14f3!tM&T!ur3S1UQ!uh1Q1T!ui8Q14f4!sm&V!sF$S1W!uw9XO2i201dpB0120Q18!sn17!tS,!s?16!s?,!zl$g>S1Yp-0Q!{F$h8S1Z!vy43Q1P!{w'[O1S1\!v/&\!v/&S1]!v~4!sO$^!sO&^!v~&S1_!w%4!sO$`!sO&`!sx+a!w+73Q1T!tX'b!w-5c!w-4b!w-+S1d!sr4V!sr%!y~4S1eO2S1fO2S!t:%h!xc&!u]%!u:%!to%UQ!sR%iO2S1jO2S1kO2S1lg00hiS1mp-0!s%%i211BpB1121!w2%id!s?%!x&$8O4S1n!|t%jKS1oQ1]g00k=S1p!wd+l0!s1,fS1qO3S1rQ1]O4S1sQ1hQ1kQ!t@-!t;+Q!t$$Q1o!u1$!sv&Q1rQ1_O4S1tQ1gQ1j!saCa!sa1aO4S1uQ1fQ1i!sF$c!v'$!sj9g00mVS1vg00n4S1w!xG$!st/KO4!wd1[!{#;P!s?,S1xf0O;Q1e!s%$!sv/eO4O6O;O;O;Q1XQ1Xg00no!sG$XO2S1yO9i225lemma!|Q$2g00o[S1z!|1/2!|f75!|a65O3O2Q!|W'Q1ZQ1l!yG=NQ1dQ!~71S1{O2S1|O2S1}O2S1~O2!wWC]Q1s!xa$~!xdFt!xP$}!xSFu!x?$|!sPCU!w71UO4!wK${!s^=vQ1w!us$!s^/NO4!}h-`!}c'20!w&1b!}Z-Q!sC3T!#6%$21!sF&!tPA20!tP020!z965!z465O3f0!yi%!yo/Q1yO9!yY%Q!yT&5O2Q10Q12!#:~%0O1!s0$8!vZ$!#6X/f1!#4}%22O1S2!y\$<Q23!#:T9!sL%4!sL&4!#6T&25!t$/f0!sF$f0!#6J&26!sB$IQ11f2Q1JO3S27!#<Y2!#6J128Q1MQ27O1S29!wh+f!#=?73!wF&:!#:I6!uj2f1!#?F'!s2$!tr+;!ub2!sO-!s2$!#=88!sL-H!su-Q19Q28Q!u0-Q1Hf2!#<c+!tz5S2<!s,%=O2i231z!xB$3!x4';!x41!vq%25Q!s\%Q2=O2!sW1G!sW2!uV0!wi-!uL%!sm4g012N!zd'qQ1OO4Q1GQ13f0!yH'>O1g01CL!s8'O6Q1;Q!s=%0?n!s=/H!s=&186!s=,i241X!t<$4Q16O1!vW%4Q2!#B#%2?g01E6!za%!vW%6!{'62?O1S2@!zR&@!zx;!sL$A!sL&A!#BN9!sL%B!sL&B!sr/!z=$0!z|&C!#Al1Q13f2!#=c+2S2D!{83!{5$CO1S2E!#>a/2D!#Bi:Q13f3!s{-Q1!#Ee9!v0316O1S2F!u<&F!#EX:!sL$G!sL&G!#EX:!sL$H!sL&H!{F/CQ1x!#5h&!uJ/S!{K+1!t|7O2eQ18g01F\S2I!ug,22f0O3Q!s9-f1f0O3O2ei255flush!yD$5i261s!s1$6o").
Qed.

  (** *** the arm *)
  Theorem huff_safe6u_gz : forall ds f,
    DeflHuff6u_M.huff_safe6u FBSAFE (set_gzhead ds g) f <-> DeflHuff6u_M.huff_safe6u FBSAFE ds f.
  Proof.
    intros ds f. unfold DeflHuff6u_M.huff_safe6u.
    rewrite gzsw_lz_fuel, gzsw_ds_w_size, gzsw_ds_hash_size, gz_hloop_ok, gzsw_deflate_huff_loop.
    autorewrite with gzsl.
    destruct (deflate_huff_loop (lz_fuel ds) ds f) as [X [o|]]; cbn [fst snd]; [reflexivity|].
    rewrite gz_htail_ok. reflexivity.
  Qed.
End Gz.
