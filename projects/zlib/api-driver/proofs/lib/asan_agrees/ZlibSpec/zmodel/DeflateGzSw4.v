(*              GZH_BLIND chunk 4 (generated; see DeflateGzSw0) *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflateGzSw4 () := KReplay.lz_vm "#$T7I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel8GzHeader9gz_h!s0$00!s~f<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC!tjr9ds!te$usI!tF72eq!t~/!s@$9Datatypes4bool!u$4!sF-negbC56Stdlib6ZArith6BinInt1Z3eqb!uEs;EXTRA_STATEK!uG;1!tDs:set_gzhead!t%nGzSw0>gzsw_!wk;!w1-prod!wq>6option00K!shA1K!shC2!tR=list00C!}Mqh_extra!wztds_pending!t%f6ZIface6wrap32!{Y=su!{v=4land!v[o=!v[+_lenK!#3|>2!sD=8positive!y2/!sK=3!wowgzindex!z8<3sum!z7h9!}2+:!vW&oop!{y<3nat0!x\=6to_nat!teqcopy!{xy;set!{y+!{$<add!uGp;hcrc_update!uHx!yR&!{e@!#8`x!#7Y$!t%tNAME!#;$7!#7R41!#51l4Z_OK!#:|r3gzP!szs=gzsw_gzP_pair!t+s?!#<~&!#92l!t-9!zu4!#5I61!sEA2!tlr3!tl%!#41w!ut$@!t-$!#46-!u7r!t/%!#3yx!u82!x/&!y7y!#3ew!xQ-!#;C+!#8;oC!#Lx&!t-%st!#8Cu8!v:%rm!#6wscset_adle!#NDs7ds!u%k!w3'Lz:crc32_init!#R0r5cstr!#BPh!{C0<!#L\+!x-p!#8g,!y4{8put_byte!#GKF2!tLtds_level!#T:;3or!#T9=le!#T9f!#>i%>Z_HUFFMAN_ONLY!ubs;!y6%ategy!uH>t!#V[s7OS_CODE!#3_sBUSY!#CX$!~_p=flush!#<9u!u+$>set_last_!t5$!#H-?3!~&y!}%'!t+y!|a+!t+r@!#5;,!{'%!t/rB!t/$!xk{!t1$C!#6J'!xp,!t2f7!t2&!#>f'gzip!#en%!t,f!#Xh'8gzh_text!s{thcrc!s{tname!s{o;gzh_commen!uxutime!#Xa<shift!x:p6gzh_os!#68mGz;crc!|Iz4H!~]%!{Gx!t7/!#LZ%!u@~F!u;6_gz!t5nSt!#na%!#j{w4B!#Ss+head_se!#`;pE!v?8!v>s:HCRC!#>}k!t%0C!#X7+_buf_size!v@p9need_roo!#H^tcs!#NjsGzSw0!}v&!v7x!z\0!#rY$!v?o!w>,B!zX'hcrc!#T6k!#EQ+;putShortMSB!xHs7ds_wrap!s~s;cs_total_in!yKs!#R7'!u/r!y?$@!#G3&!w8v!t/$8gzsw4_t1!#8%vw_bits!#>pA!#HSf!#QT%:Z_DEFLATED!xTs!#}C'!uJB3lo!#\1s!#Rt%start!t&tPRESET_DICT!wo=modulo!#3Mo<adler!#][%!wts!#NF-!vUk!#L/3zlib!#Cft!#>6$GZIP!#rgA!$0p$1!~osK!#FB:_gz!tZB2!#4Kyc!#Vbr4;!t#'!#FRp!u'02!$5R<and!#]Xs<FINISH!#D[x;cs_avai!#<-i!|Y':err_return!#8Sl;Z_BUF_ERROR!}NtINIT!w%t!yM$!#qS%!v/o!t-0!#QR0!#4jx!|j02!|j~1!zCnAd!xO-Check!zJm7Z_BLOC!$&;sF!x;/!u/w>Z_STREAM!|Vl!t#&8Z_!#4W$!#5Vs!#4Q'ou!#A\s=ds!#d<x4RAN!y4t!#XJ'!u%p!~C81!~C~0!t#zg2!v+zg!#5I}g1!u'{!x1~g0".
Local Open Scope Z_scope.

(*                        (               , P2 base speed; proof-only): a LOCAL copy of DeflateGzSw0's walk
   (gzpush0 .. gzsolve3, its l.330-435, verbatim but for the names and the rewrite database), whose rewrites use
   gzsw4loc: the 30 rules of DeflateGzSw0-3 the walked bodies name (                    ) and this file's lemmas
   as they are proved, against the 253 of gzsw. Each let of a walk ran several autorewrite passes over all 253
   rules (deflate_core_gz 16.4 s, deflate_trailer 8.4 s cold); the gzsw rules this file exports are unchanged *)
Local Ltac gzpush0_4 :=
  repeat progress (autorewrite with gzsw4loc; cbv beta iota; repeat rewrite gzsw_if; repeat rewrite gzsw_ifp).
Local Ltac gzpairs_4 :=
  repeat (match goal with
          | |- context [fst ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          | |- context [snd ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          | |- context [gzP _ ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          end; autorewrite with gzsw4loc; cbv beta iota).
Local Ltac gzvars_4 :=
  repeat match goal with
  | |- context [match ?t with TL => _ | TD => _ | TB => _ end] => is_var t; destruct t
  | x : option _ |- _ => destruct x
  | x : block_state |- _ => destruct x
  | x : loop_out |- _ => destruct x
  | x : rb_dst |- _ => destruct x
  | x : bool |- _ => destruct x
  | x : _ * _ |- _ => destruct x
  | x : _ + _ |- _ => destruct x
  end.
Local Ltac gzsums_4 :=
  repeat match goal with
  | |- context [extra_loop ?a ?b ?c ?d ?e] =>
      lazymatch c with set_gzhead _ _ => fail | _ => destruct (extra_loop a b c d e) as [[[? ?] ?] | ?] end
  | |- context [str_loop ?a ?b ?c ?d ?e] =>
      lazymatch d with set_gzhead _ _ => fail | _ => destruct (str_loop a b c d e) as [[? ?] | ?] end
  end.
Local Ltac gzifs_4 := repeat match goal with |- context [if ?c then _ else _] => destruct c end.
Local Ltac gzlet_4 g :=
  match goal with
  | |- (let x := ?v in _) = ?R =>
      match R with
      | context [let y := ?v0 in _] =>
          let E := fresh "E" in
          first [ assert (E : v = set_gzhead v0 g) by (gzsolve3_4 g)
                | assert (E : v = gzP g v0) by (gzsolve3_4 g)
                | assert (E : v = v0) by (gzsolve3_4 g) ];
          try rewrite E; clear E;
          match goal with
          | |- (let x := ?v1 in @?b x) = ?R1 =>
              match R1 with
              | context C [let y := v0 in @?b0 y] =>
                  let R2 := context C [b0 v0] in
                  let R3 := eval cbv beta in R2 in
                  let L := eval cbv beta in (b v1) in
                  change (L = R3)
              end
          end;
          let w := fresh "w" in generalize v0; intro w
      end
  end
with gzmatch_4 g :=
  match goal with
  | |- (match ?e with (_, _) => _ end) = ?R =>
      match R with
      | context [match ?e0 with (_, _) => _ end] =>
          first [ let E := fresh "E" in assert (E : e = gzP g e0) by (gzsolve3_4 g); try rewrite E; clear E;
                  let a := fresh "a" in let b := fresh "b" in destruct e0 as [a b]
                | let E := fresh "E" in assert (E : e = e0) by (gzsolve3_4 g); try rewrite E; clear E;
                  let a := fresh "a" in let b := fresh "b" in destruct e0 as [a b]
                | 
                  lazymatch e0 with ?h _ => idtac | _ => fail end;
                  let ee := fresh "ee" in let E := fresh "E" in
                  remember e as ee eqn:E; autorewrite with gzsw4loc in E; cbv beta iota in E; subst ee;
                  lazymatch goal with |- (match ?e1 with (_, _) => _ end) = _ =>
                    lazymatch e1 with context [e0] => idtac | _ => fail end end;
                  destruct e0 ];
          autorewrite with gzsw4loc; cbv beta iota
      end
  end
with gzif2_4 g :=
  match goal with
  | |- (if ?c then _ else _) = ?R =>
      match R with
      | context [if ?c0 then _ else _] =>
          let E := fresh "E" in assert (E : c = c0) by (gzsolve3_4 g); try rewrite E; clear E;
          destruct c0; cbv beta iota
      end
  end
with gzwalk_4 g :=
  repeat progress (first [ gzlet_4 g | gzmatch_4 g | gzif2_4 g | progress gzvars_4 | (gzpush0_4; gzpairs_4; gzsums_4) ])
with gzsolve3_4 g :=
  gzwalk_4 g;
  first [ reflexivity
        | cbv beta iota zeta delta [gzP]; gzpush0_4; gzpairs_4; gzvars_4; gzpush0_4; cbn [fst snd]; reflexivity
        | gzifs_4; cbv beta iota zeta delta [gzP]; gzpush0_4; gzpairs_4; gzvars_4; gzpush0_4; cbn [fst snd]; reflexivity ].
#[local] Hint Rewrite gzsw_ds_status gzsw_set_status gzsw_ds_pending_buf_size gzsw_ds_pending gzsw_set_pending gzsw_ds_wrap gzsw_set_wrap gzsw_ds_gzindex gzsw_set_gzindex gzsw_ds_last_flush gzsw_set_last_flush gzsw_ds_w_bits gzsw_ds_strstart gzsw_ds_level gzsw_ds_strategy gzsw_ds_strm gzsw_set_strm @gzsw_gzP_pair @gzsw_fst_pair @gzsw_snd_pair gzsw_deflateStateCheck gzsw_put_byte gzsw_flush_pending gzsw_deflate_blocks gzsw_crc_pending gzsw_hcrc_update gzsw_str_loop gzsw_deflate_comment_state gzsw_copy_extra gzsw_extra_loop : gzsw4loc.

Lemma gzsw_deflate_extra_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_extra_state gzh (set_gzhead s g) = gzP g (deflate_extra_state gzh s).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "#$&Np%1p%2p'2g0000g001HS10g002hS11g003FS12Q!s1%dS13f1O1!s5%5>S14g005XS15g0068S16g006VS17f0g0073S18O2O1Q16Q17Q13f!s3$!s:$S19O3i201zpB0120g008OS1:Q15!sU,1!sU-;O2Q14!sE$;Q1;O3eQ13g008iS1<f1f0O2S1=O1S1>g00:D!s9%O6!s['!sz%>!sv&!sh$Q12!sA$9!s+$4g00;cS1?Q!ux$<CS1@Q11O1O2S1A!sI$A!uN$<eS1BQ10Q!sF&Q1<f3f2O2S1Cg00=ES1D!s_%4S1EQ1@g00=gS1F!sT&Ag00>GS1Gf4O1g00?]S1HQ1<f4f3O2S1I!w%'A8S1Jg00BIS1Kg00BfS1Lg00CDS1Mf6!sc$D^g00E<S1NQ!s%Lg00EaO1!s$AS1OO2S1Pg00FFS1QQ1<f5f4O2S1RO1!vb%1g00GaS1SQ1?!s%$0Q1!vM$T!s-&U!s9$Ag00H@S1Vg00IXS1WQ1Wg00J7S1Xf0!t='Yf7Q1<f6f5O2S1Z!x-$5!s|$TQ11!wC$!t2+Q1Af1g00JWS1[f<f1f2O3!w~%KoS1\!wn$MKS1]Q1Hf0O1f3O!wg$^!sK%MhS1_f>f0!s^,OAS1`!s^$P]S1aO2S1b!t;$!xY/g00Q;S1c!sN$RVS1dO2S1eQ!x_-fi212s1pB2121S1g!s/%!s+/i222p0i234beg1n2001122000120121123i241pi254lft!sG'4!sG'2125S1h!tg1!t_$T!wY&TSO2S1iO4S1ji261x!si&600021112410!tV$73lft!tc$7i283be!t|%8!t&1Q1cQ1CQ1dO2!u_,i291ln1!s}0900S1kn010!s#$!uI$g00UbS1l!tw+!}%%A!~C,3!~C+!uI23!vu/m!s=$!|Q+Q!|L%Q1H!s,%1Q1JQ1KQ1PQ1Qf5!z_+Q1SQ!zD'Q1VQ1Yf7f6!yr'hQ1j!v:9!v3%!v+:f3!v'2!u~7n!u~1O3O3i2:1bpB012:!#3{&5Q14Q!#3d+!t93I!uy/o!uy55!uy$Q1R!uz0LQ1Mf7O1Q!}y%pQ1QQ1Z!v2?8Q1<f7f6O2S1q!}0EQ1[f=!}'+Q!|d$Q1_f?!|_+Q!{_7!{Q7!{D9r!w_Y!vO$!w`B!w]1Q!zX-3!wL9f4!su,!wH;!s,%!wG+pQ1Qf6!w7@f7!w,'!ubZf4!uaRO3O3f0Q12!tT$E!s+$!z:%of0O3!zV$4Q1:!sE%!#<\%!sP%EO3eQ!}z1mO3S1sg00W6S1t!s@,!}l/!#<k%!sj%s!sj$:!v`-O1S1u!~#&!t=&!s5'!s<'3!w%+u!wA0!s|%!wR/f0!{o$qO1S1v!{r39!{r+w!{r$<f8f7O2S1x!wj?:Q1<f9f8O2S1y!{{I?!{{6A!{{kz!y?HS1{!{~6Z!yC2S1|!yF5!xQ/5!v}6!#3Z$!vy+wQ1Qf8!v`@f9!vV'!u3K}!{O56!u2$S1~!{R?!{D'!u$'2!t`$!u%,4Q11!u;%8O1!{T&0!zN$!sM'!zA&!s\,!s<%3eQ1vg00XTS20!#5z$!{>&1Q1v!sL+!t@,8!t@,!vU$!zI1;!zI'21!zI&:f9O2!vd%S22!vg9<Q1<f;f:O2S23!zIIA!zI6C!zIj24!#4bI!yf,8Q1H!}>%!v-'!uw$f:!up'5!up:f;!uf&!tCJO3!xL,!xv+Q!tI+4!tO/f0!zz$25!y#3!ww-:!ww+6!sn&!t~%7!yF+27Q27!y>$QQ1yO1S28g00Z4!#3B$!yC,!tC%6Q2!#@{$27!yL+!us&!yH-!u~4=Q1<f<f;O2f3!xmGB!xm6D!xmk9!wPB!xg/:!vl0<!vl&Q1Qf;!#3A>=f<!u_&!t<D!x`5!st&O2S2:!t&,2:!yj-2f0O5S2;!vf,2:!vf/2:f1g00[TS2<!tj'B!w8'B!w3'<f1f?O2f0O4f2O4O3!vb3612:!vb69g00\3S2=!t%'<f0f;O2!sg+!u_%0!u_&6S2>!u5$!#;>$!vK,f0!v=?!wM/;!w&4W!s%$Xf!#OV%!w8&1!w8A!#FE$;1s!w7$;Q2;Q!w%/!to4!wD/!v}&!w3:Q!w-CA!w-WQ!w%1=O2S2?!w+;!|bCC!|b6E!|bk@!x5H<!xl3@!wq@f0!sS$!uM+!we5!wW^B!wWX!w&BE!w&6G!w&i!w#H>!toCD!to6F!toi!wx'T!tD-!w{;!wmMD!wmC!uhCI!uh6K!wY~!wY3B!ta5F!ta6H!taU!#90$1120f0!w7-2!s2$<Q1[fGf2f0O3fEO2S2A!s>$4Q1!sU$!sF$Hf3f1O3S2BfFO2S2CO3i2<1dpB012<Q1:Q10Q2A!#>j%0Q2AQ2AO3e!t&$Q1<f2fE!wf$3S2Dg00\R!tA%fE!#MU'0Q2D!s[$!tg&2C!tU'A!u+&!w[/5O3S2E!u{5S2F!s/%!vx/G!xM%4!vV'!sJ'!#<@'<!so$!v-+\f0Q1]Q!#c4$0fGO2S2GO1S2Hf2O2S2IO2fGO2!vE3\f1!s]%f1!#_p'2JfHO2S2K!t8,!#Gg&0!#C1+!sf/f0!sa%fHO2Q!s^+!#C9$!tm2f0O1f2!sS$!tr$L!wF,LQ2LO3eQ2HQ20!u:%O6Q1\Q2GQ2IO2S2Mg00^2f0f!s7$3!wL,M!sa$!wL'K!wL3_fLf0f6!z@1S2N!w=5IQ1\f2!ty&2O1f4O2!vT%!sT'!wG:2Ef!tq$O!w$3_fLf1f6O3S2PfJO2S2Q!sg,!zB%O!uz,OQ2O!zB$_fK!x8%IO2!yP%Rg00_S!y`%fI!zB/R!s[$!ut'Q!ut3g!u]5KQ1_fMf2f7!v21!yt;bfKO2S2S!uS3`f1Q1aO2S2TfLO2S2U!uR3S!uR,SQ2S!uR$`!uP%KO2!sc&Vg00a4f0fKQ1a!xF/V!sY$!uP'U!uP3f!uP5MQ1`f!s~%!sI/!uO5A!#R+2<Q1efMO2S2W!#T;,2X!sQ$4!sW6c!#7k$NO2!#Tp1!#ZR-!u0%W!u0+!#]W10!t9/Y!ta6cf1!t+$!t5%!#Z]'!w+/AQ2X!w+&AQ2XQ2X!w+$!tm$0fM!tm&g00bUS2Zf0fMQ1d!w+%!vV0fO3Q!#[v,MQ!#j\-O6i2=2w4!tF$=Q2TO1!x7&1fL!x7&f0O6i2>1E!w:$>i2?2w!tw%?Q2PO1!{s$!sY%JO2f6O3f0O6!sS'@2w2!sS$@Q2JO1Q1\!sQ%HO2S2[!#53%2[!#4U&!sa/A2w1!sa$AQ2BO1Q1[fHQ1<f3fFO2f1!t61B2z0!sS$B!#4T$!vh%!#tB$!#;O'1!#9}$<!sF'4!sF94!sF,0O1!yq;2?Q1iO4S2\!yb<<f1f>O2!sN$!#a%32\!xM,\Q2\!#a%1=Q1j!x%1=f0!sp$O6!uS&0O!#<S&;01!#=c&112<i2C2s0!v9$C!th'!#@],2>!#U2>!#PZ1!s^/;!s^?O3!u8$!#Y5%23!#OX$g00d5!#Oj,f:O6O6i2D2w!w&%DQ25O1Q2!xi0E1w!sC$E!#\-&!#k<$xO1!sL,!uO'{!u#/6Q1}!tW$!se$9!x-%!~v:cf5!#^#$2]f4O2S2^!}m/_!xD-|!~Z5^!~Z,!~@8~f5!~9?_!xj,_Q2_!~9'R!t_&`Q2Zf5!#h@$!~124!zE3]!t4/S2a!yI/4!sE16!ze82`!#k6,2aO3ei2F1o!#a%$F!yp'90!#@g$F!wD1k!tj/2Q1n!wD$n0112:010201!s^&:!#t/'!#Bd$!#W1%8O2!xC5g00eUS2bf2Q1=O2!t1/0Q2b!sd&3!tx$G1g!vy$G!s+$;i2H3gzh!s3$Ho").
Qed.
#[export] Hint Rewrite gzsw_deflate_extra_state : gzsw.
#[local] Hint Rewrite gzsw_deflate_extra_state : gzsw4loc.
Lemma gzsw_deflate_gzip_header : forall (s : deflate_state) (g : Z),
  deflate_gzip_header (set_gzhead s g) = gzP g (deflate_gzip_header s).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "##lVp%1p%2p'2g001HS10g002hS11g003FS12Q!s9$8iS13g00g6S14f1g00hOS15g00ijS16Q13f1f0O2S17O1S18g00kBS19O2S1:O2f0O!so&5>S1;Q10f0Q13Q14f2Q15Q16f2O1Q19O2O2S1<f1O2S1=O3i201dpB0120Q12g00lZS1>Q16f1O1Q1>Q!ss$!sq-f0!sl&f1O2Q!si%11c!si$1g008OS1?!sY,1!tL&1!tL+!u<%@O2!t%'@Q1@O3eQ!uK$n2!u^%O6Q14Q17Q1:O2S1Ag00oOf1f0Q1:O3O6!sc'A!sc$Q!ve$Q1=!s+$;g00;c!v,%<CS1BQ11O!ug$Cf0!s=$10mS1Df0g00D^S1Eg00E<S1FQ!s%'g00EaS1GO1!s$'S1HO2S1I!t0$Df0Q1E!sQ'12FS1J!s4$J!s%'!s`$S1KO1S1L!sl/MO2S1N!sl0LO1S1OO2S1P!s>'g00P]S1QO2S1R!s;$!s+;!sS%5XS1SQ!yk$6VS1Tg012kS1Uf0O1!tx'K!tO%VO2!s8$!ts,WQ!sb&14DS1Xg014aS1Yg015>S1Zg016WS1[f0O1O2g0183S1\Q!t''WO2!sx&!uc$]Q1Qn010!s#$20000!s41O2S1^!u0,18PS1_O2S1`!ww%Q;S1a!s@$9hS1bO2S1!x9%1;CS1d!tB%0!u$$Cg0068S1eQ1Tg00?]S1f!sF%QO2O1S1gg00<eS1h!sX$!xu%g01<^S1i!t1$>=S1j!u~%2g00T1!va%TSO2S1kO4Q!sa0!w0$=ES1l!yg%4!uP1S1mi221spB2122S1n!s/'o!s/'p!s/'q!s/'r!s/'!s\+t!s/'u!s/'v!s/'w!s/'x!s/'y!s/%g00UbS1z!tw+2Q14f3!}1&3!}1+!uB$!sZ&O3O3!~V'0!|N'3Q1If2O2S1{!|X%!#3O+Df1Q!{i%|f3O2S1}!sf,!~N%{!~1,{Q1{!~1$DQ13f0f!tJ$!sc$~g01>[S2!s}$Hf2!~&/~!s\$!tZ'}!tP'!}k%Q!ul'Q!u^-4Q1Df!t%%!sI/!uR;Nf4O2S21!uR8MO2S22f5O2S23!uR221!uR+21Q21!uR/4O2!sc&4Q!uM%Mf4!uM-24!sW$!tU&23!uM3w!uM56!uM&M!uM&w!uMAPf6O2S25!uM8OO2S26f7O2S27!uM35!uM,5Q25!uM/6O2!sc&8!uM&Of6!uM/8!sW$!uM'7!uM3v!uM58!uM&O!uM&v!uMARf8O2S29!uM8QO2S2:f9O2S2;!uM39!uM,9Q29!uM/8O2!sc&<!uM&Qf8!uM/<!sW$!uM';!uM3u!uM5:!uM&!s|$=!sL/!uP=:O2S2>!uP22:f;O2S2?!uF3>!uF,>Q2>!uF/:!uF+@!uF+!#;g-2@!sW$!uF'?!uF3t!uF5<Q!u<&t!u<C<O2S2A!u<5=O2S2B!u<3A!u<,AQ2A!u</<!u<+C!u<+<!u</C!sW$!u<'B!u<3s!u<5>!u<'s!u<C>O2S2D!u<5?O2S2E!u<3D!u<,DQ2D!u</>!u<+F!u<+>!u</F!sW$!u<'E!u<3r!u<5@!u<'r!u<C@O2S2G!u<5AO2S2H!u<3G!u<,GQ2G!u</@!u<+I!u<+@!u</I!sW$!u<'H!u<3q!u<5B!u<'q!u<ADf!#=o$1Q1TQ1U!t^%BO2S2JO1S2KQ!#@K$!#@>%Q1XQ1YQ1ZQ1[Q!sH%LO2Q1\Q2K!#?}'!#?uBS2MO2fB!#4@%!#3l2!tZ,!#F?$!tM;f!#E6$2NQ!#AO$1!#AO,!#AGE2OfCO2S2P!v5,2!t0$[!#@]$1!wA&!tf6!#J7$!sd$QO1S2R!ts$S2S!tv5!#JB$\Q2R!tj$S2T!tmIfCO2Q2PO3i231z!to$3!to'U!toAf0!vR5!vC$f0!v>N!tO+!tJ'!#J~'^!y4%U!{4,UQ2UO3eQ2Kg01@9!yV%O6Q2Lg01AW!s6+1DQ2JQ2MO2S2V!{N%2MfB!{N/V!sq$!{N'P!{N3p!{N5D!#8X%!yM-2!yM@2O1!wZ%!sP'!v2L!tQ/!|];`fDO2S2W!{A8_O2S2XfEO2S2Y!~}3W!vo,WQ2W!~}/DO2!sc&Z!~}&_fD!vU/Z!sW$!vU'Y!vU3o!vU5F!vU&_!uM&o!uMAcfFO2S2[!uM3af1Q1bO2S2\fGO2S2]!uM3[!uM,[Q2[!uM$a!uM%FO2!sc&^g00bUf0fFQ1b!uO/^!sY$!uO']!uO3n!uO5HQ1af!s~%!sI/!uO;df0O1fHO2S2_!uS3df1O1fIO2S2`!uM3_!uM,_Q2_!uM$d!uM%HO2O1S2ag01C8!s6&!uG+a!sS$!uG'`!uG3m!uG5JQ1d!zg%!sF,!uD51Q!#NF&!~v%SQ1e!~k&QO!sd$e!|+$f!#5~$!#Nk$2b!~>0SQ1g!uM&SQ1gQ1g!uM$f!uM%J!sY%cg00XT!s6&6!t:/Q2c!t;+g!uZ&SQ2b!sG$;Q1C!s/$!u`$!#OH-Q1iQ13f2fLO2S2dQ!#P''S2eQ1kO4S2f!sX22dQ!#Ov'S2g!}^1!vZ/L!tA%!us,2!us+!tS4f2!tI/h!tI&i!#QE12!tH/j!#3$13O3i241b!vr$4!uq'!utG3fMO2S2k!tQ,!tN&l!uq3k!tO/m!uq=M!t><f3!u_/nQ!#S{53Q!#Sv9O3O3f!z0%C!t#33Q2h!x3%o!u3&p!sL$!us$2lf0O3i251p!v<$5!{i'o!{i+!#UO2!tg6!t3$nfM!v=&!}K0CQ2p!z|&CQ2pQ2pO3eQ2eg01D[f2fL!ul+3O6!y;12iO3S2qg00W6S2r!s@/!xv%!{O&CQ2fQ2q!{|$!ux$2g!uX-mf0!t_&5!t_'g!t_,gQ2!|]%!tG0jO3S2sQ!tB/!yy/!tF,gQ2sO3en0112401020101!~k$4!{D+!#?~$KO!{K,f0O6i261E!sP$6i273w11!tr$7!#56%O1!#4g%1fI!sY'!sT'83w10!sT$8Q2\O1!#7`%1fG!#7`%!sS/92w9!sR$9Q2XO1!#:[%1fE!#:[%!sR/:2w8!sR$:Q2O!sR%2Q!#=B%!#A}6Q1[Q2Q!{}$!#AxK!t=-;2w7!t=$;Q2:!ti-AO!#HE$!sR/<2w6!sR$<!sR1?!sR6=2w5!sR$=!sR1=!sR6>2w4!sR$>!sR1;!sR6?2w!y_%?!sR19!sR6@2w2!sR$@Q26!sR-7O!#UL$!sR/A2w!xk%AQ22!sR-5O!#XG$!sR/B2w!xi%BQ1|!sR-3O!#[B$!sR/C1w!sQ$CQ1<O1Q14!#7w$1O2S2t!#^P$Q2tO!#h\,!sa&!{D%g01F?S2uQ17O1!|//0Q2u!zb$3O3ei2D1g!t5$D!s+$2o").
Qed.
#[export] Hint Rewrite gzsw_deflate_gzip_header : gzsw.
#[local] Hint Rewrite gzsw_deflate_gzip_header : gzsw4loc.
(* MANUAL (zd/gzsw/gen/manual.v): deflate_gzip_header_g *)
(** deflate_gzip_header_g READS gzhead (the Z_NULL test). Its copy with the test as a parameter z (made by
                          counted substitutions on DeflateGz.v's text) is blind *)
Definition deflate_gzip_header_gz (z : bool) (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  if z then deflate_gzip_header s
  else
    let s := set_strm s (cset_adler (ds_strm s) crc32_init) in
    let s := put_byte s 31 in
    let s := put_byte s 139 in
    let s := put_byte s 8 in
    let s := put_byte s ((if negb (gzh_text gzh =? 0) then 1 else 0)
                         + (if negb (gzh_hcrc gzh =? 0) then 2 else 0)
                         + (match gzh_extra gzh with Some _ => 4 | None => 0 end)
                         + (match gzh_name gzh with Some _ => 8 | None => 0 end)
                         + (match gzh_comment gzh with Some _ => 16 | None => 0 end)) in
    let s := put_byte s (Z.land (gzh_time gzh) 255) in
    let s := put_byte s (Z.land (Z.shiftr (gzh_time gzh) 8) 255) in
    let s := put_byte s (Z.land (Z.shiftr (gzh_time gzh) 16) 255) in
    let s := put_byte s (Z.land (Z.shiftr (gzh_time gzh) 24) 255) in
    let s := put_byte s (if Z.eqb (ds_level s) 9 then 2
                         else if Z.leb Z_HUFFMAN_ONLY (ds_strategy s) || Z.ltb (ds_level s) 2 then 4
                         else 0) in
    let s := put_byte s (Z.land (gzh_os gzh) 255) in
    let s := match gzh_extra gzh with
             | Some _ =>
                 let s := put_byte s (Z.land (gzh_extra_len gzh) 255) in
                 put_byte s (Z.land (Z.shiftr (gzh_extra_len gzh) 8) 255)
             | None => s
             end in
    let s := if negb (gzh_hcrc gzh =? 0) then crc_pending s 0 else s in
    let s := set_gzindex s 0 in
    (set_status s EXTRA_STATE, None).
(* the premise's two forms *)
Lemma gzsw_zero_eqb : forall a b : Z, (a = 0 <-> b = 0) -> (a =? 0) = (b =? 0).
Proof. intros a b H. apply Bool.eq_iff_eq_true. rewrite !Z.eqb_eq. exact H. Qed.
Lemma gzsw_ds_gzhead_set : forall s g, ds_gzhead (set_gzhead s g) = g.
Proof. reflexivity. Qed.
Lemma gzsw_gz_same : forall s, set_gzhead s (ds_gzhead s) = s.
Proof. intros []; reflexivity. Qed.
Lemma gzsw_deflate_gzip_header_gz : forall (z : bool) (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_gzip_header_gz z gzh (set_gzhead s g) = gzP g (deflate_gzip_header_gz z gzh s).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "#$^Fp%1p%2p%3p'2g005XS10g0000g001HS11g002hS12Q!s>$5>S13g00;cQ!sA$<CS14Q12O1O2S15Q10Q15f0g01F?S16g008iS17f2f!sG$8O1g00g6S19Q18g00hOS1:g00ijS1;Q!sF&kBS1<O2O2S1=!t5$10mS1>f0g00D^S1?g00E<S1@Q!s%'g00EaS1AO1!s$%S1BO1S1CO2S1DQ11Q1>f0Q1?!sT'12FS1E!s4$E!s%'!sc$S1FO1S1G!so'O1S1HO2S1I!sl0GO1S1JO2S1K!s>'g00MKS1LQ!s%,0Q12g0068S1Mg006VS1Ng01G^S1Of7!ua$P]S1PO2O1!s}$AO1Q1Pn010!s#$20000!sm%Q1MQ!sc$I3S1Qf7!sO$!s^+!u4,R!sf4O2Q14g00=gS1S!wp$!td%>GS1T!so%?Q!ul%UQ1Pi201xi211ln1011!si$210121!sq&Q!sl/1JHS1V!sl%JQ1P!sZHK]S1W!tH+E!vl$O1S1X!sg:O2!w&-BfS1Yg01M5S1Zf8!sk&!xx+B!w},[!s`/Q!s[$NJS1\Q1Zf9!u#$O2Q!sL4Q!sG%:O1Q1X!sG>;!u5,!s%%@Q!z=,O1S1]!sc6!x8%Ng012kS1^f0!u5,F!s\%_O2Q1R!yQ'14DS1`g014aS1ag015>S1bg016WS1cf0O1O2g0183S1dQ!sv'R!tB%U!xx4!y-3S1e!v=2jS1ff=O1!u//!x'-1Q1Tf>O!sY$1!sY$0CDS1gf?!sY1!vG-gf@!w11i221spB2122f0!x\5!sf$!s+%MQ1NQ1Q!t'%!{R$g01P=S1hf0!s7$S1if!uK2!#4C$OAS1j!sK+k!#4X%eS1l!uH'!ss$0Q;S1m!yl$73S1nO2S1og00=ES1p!#5&$4S1q!t{%S1r!s/%!s+eS!uw'i231zn01123!u7&1g00UbS1t!tt'f1!#6Q&Q16f!wL$9f2Q1:Q1;!s5%!#6#%u!uQ$!t#&!sz1O3O3f3g01QVf1f0O2g003FS1v!sY$7Q19f1!sx%Q17!sH%S1wO1S1x!t,$S1yO2f0!xK&3Q11f0!s^$u!#7{$zO3i241dpB0124Q1vg00lZS1{Q1;f1O1Q1{!s]%!t;&2Q1:f0!u0&f1O2Q!si%51c!si$5g008OS1|!tn4!st%!s^%!tt$}O2!t%'}Q1}O3eQ1xg00n2!u>%O6Q19Q1wQ1yO2S1~g00oOf!u6$yO3O6!sc'~!sc$Q!v1&z!u_'!w=$1Q!#99%!#8Q$!#8?'Q!#8:3!zr'O!#4F$!#7~LQ1Q!sY0!#7l9!#6E,Q1T!sX%U!#6tGQ1V!sU%!#7KHQ1W!sU%!#79D!~G$!#6O%!#6J>!#6k>;O!#6kA<O1Q!#6O2!#4j-Q1f!#4F$!#4e<?O!#4e'!#4D'!#4`9A!t~1!#4[O!s~$!x4&!#4L6Q!#3Mm20!s/%Q!#35,2Q19f3!|<&3O!|<'Q11Q!sU'O3O3!}a'1Q!~d,Df2O2S2!vO%!~D-!vS$CO2S22f3O2S2!sf-!}Y$21!}<+2!s4$3eQ1>Q17f0f!tJ$!sc$4g01>[S2!|b$Cf2!}5-24!s\$!tZ&23!tP'!}5'!}/N9O!}/T!sY/!}/I!sX$!}/M!#?S$!}/L!sU$!}/L:!{/<!|f&J!|fC!}/?=O!}/E!#>;1!}/3!{x$!}/,A!t~<gfBO!}/]!xX%!}/~!}%%6!}%54Q1>f!{L%Q11Q!sI'!|u;If4O2S27!s6$!|u3HO2S28f5O2S29!|u37O!|u+7Q27!|u/4O2!sc&:Q!|p%Hf4!|p/:!sW$!|p'9!tK'!|p'!|jH:O!|jT!sY/!|jI!sX$!|jM!#9R$!|jL!#IM$!sU:S2;O2S2<!zW0!|T&!|O?J!|OC!|p?>O!|pE!#:K1!|p3!wO$!|p,B!t~<gfCO!|p]!s~$!|p}S2=!|j56!|j&H!|j&=!|jAKf6O2S2>!s6$!|j3JO2S2?f7O2S2@!|j3>!|j,>Q2>!|j/6O2!sc&A!|j&Jf6!|j/A!sW$!|j'@!tK'!|j'!|dB;O!|dT!sY/!|dI!sX$!|dM!#9/$!|dL!#CF$!|d<B!zH2!|E&[O2S2CO2S2DQ!|F9J!|FC!|g??O!|gE!#:'1!|g3!{X$!|g,CO!|g=DO!|g]!s~$!|gwS2E!|a58!|a&J!|a&E!|a@2<f8O2S2FQ1!|a52BO2S2Gf9O2S2H!|a3F!|a,FQ2F!|a/8O2Q!#6k$I!|a%2;f8!|a/I!sW$!|a'H!tK'!|a0Y!y>+!y`$J!y<<!w]'S2KO2S2LQ!yB9!yc?@!ycFB!ycAC!yc1D!yc>E!yc^D!ycuS2M!y]5:!y]&!#5/<<O!#5/S!sY/!#5/H!sX$!#5/L!#=F$!#5/K!#GF$!#HY?!v:'!|N;Df:O2S2NQ!|N7JO2S2Of!{p$P!|N3N!|N,NQ2N!|N/:O2Q!#69$Q!|N&Cf:!|N/Q!sW$!|N'PQ!|N:!{c,!|2,R!{f<!|/'S2SO2S2T!sM5!xR$!|5B!#6D1!|53!z~$!|5,EO!|5=FO!|5]EO!|5nS2U!|/5<!|/&Y!#46'!u=+!sU'!yJ;Lf<O2S2VQ!yJ7RO2S2Wf=O2S2X!yJ3V!yJ,VQ2V!yJ/<O2Q!#5W$Y!yJ&Kf<!yJ/Y!sW$!yJ'XQ!yJ?A!x~1Z!yJ7B!x{/S2!s'$\Q!y%7D!y%AE!y%1F!y%>G!y%^F!y%iS2]!x{5>!x{,!|^,!#@m0!s]'!y';Tf>O2S2^Q!y'7ZO2S2_f?O2S2`!y'3^!y',^Q2^!y'/>O2Q!~+%a!y'&Sf>!y'/a!sW$!y''`Q!y'?C!x_1b!~_:E!x\AF!x\1G!x\>H!x\^G!x\cS2c!xV5@!xV2!{j$!#??0!s]'!xV;\f@O2S2dQ!xV7bO2S2efAO2S2f!xV3d!xV,dQ2d!xV/@O2Q!}8%g!xV&[f@!xV/g!sW$!xV'fQ!xV2!x23!}:'S2hO2S2iQ!x87G!x81H!x8>I!x8^H!x8]S2j!x25B!x22DO!#:s3!s]'!#Q>:!uR$!#x;%Q1^!wJ%BO2S2kO1S2lQ!#x6/Q1`Q1aQ1bQ1cQ!sH%mO2Q1dQ2l!#wuKS2nO2f!#N%&!yN2!tZ-!#pQ$!tM;f1O1O2S2oQ!#yG$!sS$!#yGL2pfCO2S2q!v5,v!t0$c!#z9$!#qc'!tf5!#t%$!sd$rO1S2s!ts$S2t!tv5!#t9$dQ2s!tj$S2u!tmIfCO2Q!tj+3!tj'^!tjAf0!vM5!v>$f0!v9N!tJ4!#u3'e!y/%v!}s,vQ2vO3eQ2lg01@9!yQ%O6Q2mg01AW!s6+1>Q2kQ2nO2S2w!~5&nfB!~5/w!sq$!~5'qQ1!#7e8f!#6e'S2xO!#7>8H!~+1I!sW+y!~/7J!~/1S2z!~2=S2{Q!~55I!~5WS2|!~/5D!~/&!{k-2!{k@2O1!yx%!sP'!xUL!w,$|!#8/@ifDO2S2}Q!}_62xO2S2~fEO2S30!#8/2!#{4+2}Q2}!#8/-DO2Q2hO2S31!xx&hfD!xx-3!se$!xx'30!xx3!x\3I!x\1J!x\'3!#7e7K!x\233!#7hOJ!xY+S34!x\6S35!x_5S3!#kR5F!#7b+f!#9g13!#k^8|!ur-O1S37!{R&!w1%!s5+!s<'3!v;'37!vS03!vd4f0!wc&4f!v8$!vf$L!vf+8O2S39!vi5M!vi3:!ue';Q17f3fIO2!vs/1!vs&7!tL6f4Q!t6%<!uw$!sp+=f3!w^5fIO2O3f0!sk,!zp'3<fJO2S3!#e,55!uN&M!uN+?O2S3@fKO2S3A!{#23!#e<+3>Q3>O3eQ39Q25!tw$fJ!zn/9!sF$!zn'A!tI0!vR3O!vR/S3BO2S3C!y3'!tv$6!tv&N!y%1!sK&fLO2!#=_=!t5'N!t51DO!s_$S3E!v651Q3BO2fM!s~/!uy%E!uy,EQ3E!}z/!ss$FQ3!~&$5f0Q3DfLO3O6i263w10!so$6Q3!#vP$Q17f5fKO2Q3?O2f0O6i271!#`\$7!t1';!x-$=fJO2O3e!sg$1!#;5$!#9v%f2fHO2S3G!te,GQ3GO3ei281o!y=%801!z$+!t-$8!t40!#8y9!#=h$GO2S3HQ!#8t&!#8V&!uh%F!{2;2{fFO2!$0`+7!#4P;2Q!#4A&!#3{'1!#9Y53IfGO!#AR'!#5L&!#450KO!#45+J!#9kAS3K!#4+4H!tt5J!tt%3!z>&KO!#G&<LO!#G&62!#6@8!tM'!#4|40Q34!x;&0Q34Q34O3Q3J!uc$0!wx'0!zk&h!#3Z$!}d$L!us$Q3L!ul37!sV-f3!sL$S3Mf3!sN1fK!#3F&!wy+hf2!sT&N!#3H$OQ!|813M!s\%!|11O!zJ,OQ3O!|1$!tw$2!sl%P!s{&Qg01S?!t2$!#3B0Q!s\'!sv%P!sv,PQ3P!{B$91bn01129!u5$!{>'9!{>1!w0%4!tL&0!|8%R!vE&R!vE535fH!zt2!si%JQ1hf!ys%f1!#:z2SfI!zX5r!yt5J!zn3L!zn+Q3Nf2!zk=!#Km:k!vn%T!w\21j!tz&S3U!y1%V!wi3T!vq,TQ3T!w3$j!vC%!{$$!sc$Wg00a4f0fJQ1P!wf/W!sY$!#8&&V!ur3q!ur5LQ1j!yc&!sI/!uO55Q!$C'/!uE$o!#6X$XQ!$Bt+3Y!sQ$3!sW6m!#4f$MO2Q1nO2!s[,f0O3i2:1p!t@$:!u5'!#^g+!sp1f0!sa,!tc6mf1!t-$!t7%!sO'!w-05Q3Y!w-&5Q3YQ3Y!w-$mQ3F!sa$g00bUf0fLQ1n!v}%!vO0qO3g00W6!s:/o!t9-6i2;3w12!t@$;Q3UO1!x3&1fK!x3&f0O!#Am$7i2<3w11!sS$<Q3SO1!{C/!s\%IO2S3Z!|-&Z!~}2!sp+!#:e&IO!#EN;Q3G!#7}3Q3H!#8z4!tn/=2w9!t&$=Q2~O!#9x+EO2Q2x!uB1>2w8!sR$>Q2p!sR%2r!#J$%!#Q%6Q1cQ2rO1O2Q!#P|K!t=-?2w!um%?Q2e!ti-AO2Q2b!sR1@2w6!sR$@Q2_!sR-?O2Q2Z!sR1A2w5!sR$AQ2W!sR-=O2Q2R!sR1B2w4!sR$BQ2O!sR-;O2Q2J!sR1C2w!zG%CQ2G!sR-9O2Q2B!sR1D2w!yY%DQ2?!sR-7O!#y[$!sR/E2w!yX%EQ28!sR-5O!$'j$!sR/F2w!#A$$FQ22!sR-3O!$6&$!sR/G1w!sQ$GQ1uO1Q1=!sC,!#84%1!w]$!}_&g01T`S3[f3f2Q1wO3!|H/0Q!s?%f1O3O3O3ei2H1g!t,$H!s+$2i2I3gzh!s3$I!s+$3o").
Qed.
#[export] Hint Rewrite gzsw_deflate_gzip_header_gz : gzsw.
#[local] Hint Rewrite gzsw_deflate_gzip_header_gz : gzsw4loc.
(** A: the model's header through the copy, unconditionally (the rewrite rule the walk uses) *)
Lemma gzsw_gzhdr_gz : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_gzip_header_g gzh (set_gzhead s g) = gzP g (deflate_gzip_header_gz (g =? 0) gzh s).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "#$g}p%1p%2p%3p'2g0000g001HS10g002hS11g003FS12Q11f0Q!s6$5>S13g00;cQ!sN$<CS14Q11O1O2S15g005XS16Q!s1$6VS17f0g00P]S18O2S19g01F?S1:g008iS1;f2f!sa$<O1g00g6S1=Q1<g00hOS1>g00ijS1?Q1<O1S1@g00kBS1AO2S1BO2S1C!tU$10mS1D!t8$D^S1Eg00E<S1FQ!s%'g00EaS1GO1!s$%S1HO1S1IO2S1JQ10Q1Df0Q1E!sT'12FS1K!s4$K!s%'!sc$S1LO1S1M!so'O1S1NO2S1O!sl0MO1S1PO2S1Q!s>'g00MKS1RQ!s%,6!vr%68S1SQ17g01G^S1Tf7O1Q18O2O1!ss$G!s5$n010!s#$20000!sc%Q!s^'I3S1U!s^3!u&,V!sf4O2Q14g00=gS1W!x-$!tZ%>GS1X!so%EQ!ub%YQ18i201xi211ln1011!si$210121!sq&Q!sl/1JHS1Z!sl%PQ18!sZHK]S1[!tH+K!vb$O1S1\!sg:O2!vx-BfS1]g01M5S1^f8!sk&!xn+H!ws,_!s`/Q!s[$NJS1`Q1^f9!u#$O2Q!sL4Q!sG%:O1Q1\!sG>;!u5,!s%%FQ!z3,O1S1a!sc6!x8%7g012kS1bf0!u5,L!s\%cO2Q1V!yG'14DS1dg014aS1eg015>S1fg016WS1gf0O1O2g0183S1hQ!sv'V!tB%Y!xx4!y-3S1i!v=2jS1jf=O1!u//!x'-0Q1Xf>O1Q1Df1!sY$0CDS1kf?!sY1!vG-kf@!w11i221spB2122f0!x\5!sf$6!s+$SQ17Q1U!t'%!{R$g01P=S1lf0!s7$S1mf!uK2!#4Y$OAS1n!sK+o!#4n%eS1p!uH'1O1g00Q;S1q!yl$73S1rO2S1sg00=ES1t!#5@$4S1u!t{%S1v!s/%!s+eS1w!s/%!u201g00UbS1x!to'f1!v$$5Q17f!ux%Q1:f!~Q$=f2Q1>Q1?!s5%AO2O2S1y!uT$!t&&i231zn01123!t/'O3O3pB0123Q19!t&$6Q13!t0$6Q15f0Q1:Q1;f3f!su$z!t8$Q1z!t9%Q!s7%!t:&{!t:$!#6O$!#5g$!#5U'Q!#5P3!x:'T!}f%!#5FLQ1U!sY0!#549!#3e,Q1X!sX%Y!#4<GQ1Z!sU%!#4kHQ1[!sU%!#4YD!{g$!#3o%!#3j>P!#3jB!#43><O1Q!#3o2!~2/Q1j!}f%!~,=!|l$!~,%!}d+!~$:A!t~1!}{P!s~$!x4&!}l7Q!|mo|!|m7Q!|h-2!{X-f3O!|`$3!|`&!s5$!{L&}!th$!su,!|[2f0g01QV!#@g$Q1!vQ%;!}U&BO!s=&0!|s$0f!sB%}!|k%~O3i241d!}F$4Q12g00lZS20!~3'2!s]&!sw&3Q1>f0!tg&f!we$!si$51c!si$5g008OS21!sY'yf1O2S2!sP$!sn$22Q22O3eQ1@g00n2!u+%O6Q1Cg00oOf2f1Q1BO3O6!tH'C!sX$!uO'~!uA'!vV$!~\W9O!~\T!sY/!~\I!sX$!~\M!#>H$!~\L!sU$!~\L!~@$!~;?P!~;C!~\?=O!~\E!#=01!~\3!}M$!~\,A!t~<kfBO!~\]!s~$!~\~!~\/23!s/%!~N/3Q1=f4!~?&4O!~?'Q10Q!sU'!#;c'4!t^$!~&+Jf3O2S!s<&!}~-!vS$IO2S25f4O2S26!sf+!};%24!}1,4Q24!}1$DQ1;f0f3O2!sc&7g01>[S28f0Q1If3!}5-27!s\$!tZ&26!tP'!}5'!}/N:O!}/T!sY/!}/I!sX$!}/M!#;D$!}/L!#H_$!}/K;!{/<!|f&P!|fC!}/?>O!}/E!#<71!}/3!{x$!}/,B!t~<kfCO!}/]!s~$!}/~!}/$S29!}%55Q1Df!{L%Q10Q!sI'!|u;Of5O2S2:!s6$!|u3NO2S2;f6O2S2<!|u3:O!|u+:Q2:!|u/5O2!sc&=Q!|p%Nf5!|p/=!sW$!|p'<!tK'!|p'!|jH;O!|jT!sY/!|jI!sX$!|jM!#9R$!|jL!#E>$!sU:S2>O2S2?!zW0!|T&!|O?P!|OC!|p??O!|pE!#:K1!|p3!{a$!|p,C!t~<kfDO!|p]!s~$!|p}S2@!|j57!|j&N!|j&@!|jAQf7O2S2A!s6$!|j3PO2S2Bf8O2S2C!|j3A!|j,AQ2A!|j/7O2!sc&D!|j&Pf7!|j/D!sW$!|j'C!tK'!|j'!|dB<O!|dT!sY/!|dI!sX$!|dM!#9/$!|dL!#CF$!|d<E!zH2^!#Yo'S2FO2S2GQ!|F9P!|FC!|g?@O!|gE!#:'1!|g3!{X$!|g,DO!|g=EO!|g]!s~$!|gwS2H!|a59!|a&P!|a&H!|a@2?f9O2S2IQ1!|a52EO2S2Jf:O2S2K!|a3I!|a,IQ2I!|a/9O2Q!#6k$L!|a%2>f9!|a/L!sW$!|a'K!tK'!|a0]!y>+!y`$M!y<<!w]'S2NO2S2OQ!yB9!yc?A!ycFC!ycAD!yc1E!yc>F!yc^E!ycuS2P!y]5;!y]&!#5/<=O!#5/S!sY/!#5/H!sX$!#5/L!#=F$!#5/K!#GF$!#HY?!v:'!|N;Gf;O2S2QQ!|N7MO2S2Rf<O2S2S!|N3Q!|N,QQ2Q!|N/;O2Q!#69$T!|N&Ff;!|N/T!sW$!|N'SQ!|N:!{c,!|2,U!{f<!|/'S2VO2S2W!sM5BO!|5E!#6D1!|53!z~$!|5,FO!|5=GO!|5]FO!|5nS2X!|/5=!|/&]!#46'!u=+!sU'!yJ;Of=O2S2YQ!yJ7UO2S2Zf>O2S2[!yJ3Y!yJ,YQ2Y!yJ/=O2Q!#5W$\!yJ&Nf=!yJ/\!sW$!yJ'[Q!yJ?B!x~1]!yJ7C!x{/S2^O2S2_Q!y%7E!y%AF!y%1G!y%>H!y%^G!y%iS2`!x{5?!x{,!|^,!#@m0!s]'!y';Wf?O2S2aQ!y'7]O2S2bf@O2S2c!y'3a!y',aQ2a!y'/?O2Q!~+%d!y'&Vf?!y'/d!sW$!y''cQ!y'?D!x_1e!~_:F!x\AG!x\1H!x\>I!x\^H!x\cS2f!xV5A!xV2!{j$!#??0!s]'!xV;_fAO2S2gQ!xV7eO2S2hfBO2S2i!xV3g!xV,gQ2g!xV/AO2Q!}8%j!xV&^fA!xV/j!sW$!xV'iQ!xV2!x23!}:'S2kO2S2lQ!x87H!x81I!x8>J!x8^I!x8]S2m!x25C!x22EO!#:s3!s]'!#Q>:!uR$!$%9%Q1b!wJ%CO2S2nO1S2oQ!$%4/Q1dQ1eQ1fQ1gQ!sH%pO2Q1hQ2o!$$sKS2qO2fC!v{&!yN2!tZ-f!wf$!tM;f!$4c$2rQ!$&E$!sS$!$&EL2sfDO2S2t!v5,2!t0$g!$'7$1!z,&!tf6Q1;f1!sd%uO1S2v!ts$S2w!tv5f0!v<&v!tj$S2x!tmIfDO2Q!tj+3!tj'b!tjAf0!vM5!v>$f0!v9N!tJ3!#tm+i!y/%y!}s,yQ2yO3eQ2og01@9!yQ%O6Q2pg01AW!s6+1DQ2nQ2qO2S2z!~5&qfC!~5/z!sq$!~5'tQ1!#7e8j!#6e'S2{O!#7>8I!~+1J!sW+|!~/7K!~/1S2}!~2=S2!#vo$!~51J!~5WS30!~/5E!~/&!{k-2!{k@2O1!yx%!sP'!xULQ10Q!tQ'!#8/:lfEO2S31Q!}_62{O2S32fFO2S33!#8/131!y:+31Q31!#8/-EO2Q2kO2S34!xx&kfE!xx-34!sW$!tU&33!xx3!x\3J!x\1K!x\'35!x\7L!x\236!#7hOK!xY+S37!x\6S38!x_5S3!#kR5G!#7b+j!#9g13!#k^721!ur-O1S3:!{R&!w1%!s5+!s<'3!v;'3:!vS03!vd4f0!wc&4fKO!ta%kfM!vf+;O2S3<!vi5N!vi3=!ue'>!$3x$JO2!vs/1!vs&;!tL6f4Q!t6%?!uw$!sp+@f3!w^5fJO2O3f0!sk,!zp'3?fKO2S3!#e,55!uN&N!uN+BO2S3CfLO2S3D!{#3!#e<+3AQ3AO3eQ3<Q28!tw$fK!zn/<!sF$!zn'D!tI0!vR3P!vR/S3!|m$F!y3'!tv$6!tv&O!y%1!sK&fMO2!#=_=!t5'O!t51GO!s_$S3H!v651Q3EO2fN!s~-!uy&H!uy,HQ3H!}z/!ss$IQ3GO2!}z%3GfMO3O6i263w10!so$6Q3!#bu$Q1;f5fLO2Q3BO2f0O6i271E!uH$7!t1'>!x-$@fKO2O3e!sg$1f0O1!#9v'f2fIO2S3J!te,JQ3JO3ei281o!y=%801!z$+!t-$8!t40!#8y9!#=h$HO2S3KQ!#8t&!#8V&!uh%G!{2;2~fGO!$0`,;!#4P;2Q!#4A&!#3{'1!#9Y53LfHO!#AR'!#5L&!#450LO!#45+M!#9kAS3N!#4+4I!tt5K!tt%3!z>&LO!#G&<MO!#G&62!#6@8!tM'!#4|46Q37!x;&6Q37Q37O3Q3M!uc$!$4^'6!zk&l!#3Z$!}d$O!us$Q3O!ul3;!sV-f3!sL$S3Pf3!sN1fL!#3F&!wy+lf2!sT&Q!#3H$RQ!|813P!s\%!|11R!zJ,RQ3R!|1$!tw$2!sl%S!s{&Tg01S?!t2$!#3B0T!s\&!sv&S!sv,SQ3S!{B$91bn01129!u5$!{>'9!{>1!y5$37!tL&0!|8%U!vE&U!vE538fI!zt2!si%MQ1lf!ys%f1!#:z2VfJ!zX5v!yt5K!zn3M!zn+Q3Qf2!zk=!#Km:o!vn%W!w\21n!tz&S3X!y1%Y!wi3W!vq,WQ3W!wi$n!vC%KO!xc'Zg00a4f0fKQ18!wf/Z!sY$!#8&&Y!ur3u!ur5MQ1n!yc&!sI/!uO55Q!$L%/!uE$s!#6X$[Q!$Kr+3\!sQ$3!sW6q!#4f$NO2Q1rO2!s[,f0O3i2:1p!t@$:!u5'!#^g+!sp1f0!sa,!tc6qf1!t-$!t7%!sO'!w-05Q3\!w-&5Q3\Q3\!w-$qQ3I!sa$g00bUf0fMQ1r!v}%!vO0uO3g00W6!s:/s!t9-6i2;3w12!t@$;Q3XO1!x3&1fL!x3&f0O!#6T$7i2<3w11!sS$<Q3VO1!{C/!s\%JO2S3]!|-&]!~}2!sp+!#:e&LO1!#7|:Q3J!#7}3Q3K!#8z4!tn/=2w9!t&$=Q32O!#9x+FO2Q2{!uB1>2w8!sR$>Q2s!sR%2u!#J$%!#Q%6Q1gQ2uO1O2Q!#P|K!t=-?2w!um%?Q2h!ti-BO2Q2e!sR1@2w6!sR$@Q2b!sR-@O2Q2]!sR1A2w5!sR$AQ2Z!sR->O2Q2U!sR1B2w4!sR$BQ2R!sR-<O2Q2M!sR1C2w!zG%CQ2J!sR-:O2Q2E!sR1D2w!yY%DQ2B!sR-!}a$P!sR1E2w!yX%EQ2;!sR-6O!$'j$!sR/F2w!#A$$FQ25!sR-4O!$6&$!sR/G1w!sQ$GQ1}O1Q1{!sC,!#84%1!w]$1!s:$9g01VG!st%0O2S3^O1g01Wa!s6%!#4V%5g01YDf2Q3^O!#4:/0g01T`Q19f2f1O3O3O3ei2H1g!tQ$H!s+$2i2I3gzh!s3$Io").
Qed.
#[export] Hint Rewrite gzsw_gzhdr_gz : gzsw.
#[local] Hint Rewrite gzsw_gzhdr_gz : gzsw4loc.
(** the ruling's form for the header (                   ): when the two gzheads agree on zero *)
Lemma gzsw_deflate_gzip_header_g : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_gzip_header_g gzh (set_gzhead s g) = gzP g (deflate_gzip_header_g gzh s).
Proof. intros gzh s g Hz; rewrite gzsw_gzhdr_gz; rewrite <- (gzsw_gz_same s) at 2; rewrite gzsw_gzhdr_gz, <- (gzsw_zero_eqb g (ds_gzhead s) Hz); reflexivity. Qed.

Lemma gzsw_need_room : forall (s : deflate_state) (g : Z),
  need_room (set_gzhead s g) = gzP g (need_room s).
Proof. intros; cbv beta iota delta [need_room]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_need_room : gzsw.
#[local] Hint Rewrite gzsw_need_room : gzsw4loc.
Lemma gzsw_deflate_hcrc_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_hcrc_state gzh (set_gzhead s g) = gzP g (deflate_hcrc_state gzh s).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "#$?8p%1p%2p%3p'2g0000g001HS10g002hS11g003FS12Q!s1%dS13f1O1!s5%5>S14g005XS15g0068S16g006VS17f0g01ZgS18O2O1Q16Q17Q13f!s3$!s:$S19O3i201zpB0120g008OS1:Q15!sU,1!sU-;O2Q14!sE$;Q1;O3eQ13g008iS1<f1f0O2S1=O1S1>g00:D!s9%O6!s['!sz%>!sv&!sh$Q12!sA$9!s+$4g00;cS1?Q!ux$<CS1@Q11O1O2S1A!sI$Af!s@$eS1BQ10Q!sF&Q1<f3f2O2S1Cg00=ES1D!s_%4S1EQ!sw$!sR,!sp&!t_%g01I3S1Ff4O1g00P]S1G!ue%H!s^:g0183S1Ig01\BS1JQ1C!sa$MKS1Kg00?]S1L!s;'D^S1Mg012FS1Ng00EaS1OO1O1S1PO2O2g01;CS1Q!sV$!t<$!ti,Q1Lf0O1Q!t_'Rg01]fS1S!s<%!uw/f0Q!uh-Tn010!s#$20000S1Ui211xpB2121Q1E!sE1!sj%!vy$!s{22g00T1S1VQ1!xL&WO4S1Xg01_=S1Yg00ijS1Zf1!uH%[!zV$10mS1\!sc$BfS1]f0Q1Mg00E<S1^Q!s%6!v-$!s$/S1_O2S1`O2!t\$\f0Q1]g01NJS1af1Q1MQ1N!s%'!sd+S1bO2Q1_O2!s^&!uB/g00g6S1c!yU$hOS1dQ1Zf0!s?$kBS1eO!yT$f!ve/gi222s3!vU$2S1h!s/%i231a!s1$3i242r3i252rcn10112400021012501S1in2001121000121122124!wF1100S1j!wI0Xg00Q;S1kf1g019hS1lO2S1m!uD$Q!xj%0Q1U!x=%S1ni262s2!s5$6i272r2!t[%7!t[,0S1o!t[00126127S1p!x{01g00UbS1q!xr,!zP13f3!~p+!yD23!vZ/r!}'<!|e;Q1IQ1J!t,%KQ1L!s0%!|3$Q1Q!s4%!um,Q1r!{+3!w4:r!w43sQ!v&;t!v&1O3O3i281bpB0128!#4T&5Q14!u++!|B3Q1<f4f3O2S1u!v-/v!#43?Q1Ff5!~H-w!vB@Q1u!vC'!s1&!vD'!s5&!vE/v!vEJv!vE3x!vE:!vB1Q!yA-3!v19f4!v#/y!uQ<!ukAf4!y/+4!y/04!uh3y!uhJy!uh3z!uhHO3O3f0Q12!ti$E!s+$!x~%vf0O3i291p!yG$9Q1:!sJ%!#;~%!sU%EO3eQ!|o1rO3S1{g00W6S1|!s@,!|a/!#<5%!sj%{!sj$!#=@$H!#=++HQ1HO3!vh$!zf7!yi@<f6f5O2S1}O1S1~!yu'}!w2+S20!yx$}!w63!{e1}!x[-21!#:#122!wT;!sQ0100!v@/5!u9Hf6!y7+6!u'&S23O2S24Q1Q!s:%!u,;f6!u+/5!u+36!u+<5!u+1!y2-1Q1L!~2%1!we'IQ!vv$f0!z|'24O3!#BZ$!sY'J!sY3f0Q23!sQ2:!st'!sT&K!t9+!wo&7!y%+27Q27!yC$!xQ$5f4O2S28O1S29g01`V!s9%O6Q1LQ!s>%:g00XTS2;!sA,!u5'29Q1KQ2:!t7+<!t+$!#CK%24!z26QQ1<f7f6O2S2=O1S2>!wL/S2?!yV22=!wP/@!~%3q!wx/!xj-7!u~+7!~{07!xd1S2A!xg27!t=/B!xg3CO3!w=&8!uU'!uX98f7O2S2DO1S2E!|,>2D!t>/F!uU=7!t/-f8!zz@8!sy,!sv1!zL-0Q1<!v-&!wR%G!s:$4Q10f!sB'8O1!u<%HO3i2:1d!uo$:!z-$0Q2G!yk&0Q2GQ2GO3eQ2>g01C8S2I!xQ%!yB&0Q2>!sH$!tI&2H!t;'!uF$!wU/J!uj/8Q1Qf9!ub1!wG+!tS$!|g+0!|406Q17f0!#<+%!#Gb+1O!#<@'2K!|M'S2L!|P'R!#68+RQ1RO3eS2MQ1LQ1<f0f!#Lc$2NQ2;!s4&!#L702N!t?+R!{j,K!y86SQ1<f2f:O2S2OO1S2P!y+3O!y+/Q!y+=:!{['!uY'2!uY+Q1Sf!#Br42!t#/R!{E3S!{E/K!{E9!u3$3f;O2S2T!t-3Q2T!t//U!u0=;!sx-!#CR$!#CF1S2V!#<H0!ul0!uR$O3S2W!sB$!ya'!t-0!s~$!uH+9!v/+A!#9,24!t-2<f0O3S2XQ2X!tO%!sR-!tZ%!#Ch21f?O2S2Yf0O4S2Z!tb-f0!tN'S2[!sY%!t?'!sk32f@O2!sh%\Q2\!tI%1!#>s&!sT33fAO2Q1WO4O2!{0%!{k%!sT62Y!#>u,2i2;1o!#J/$;0!#J/%!wc$!td$2ZQ2Z!#?x1!#7:1f1!ts%]O3Q!#@+,?!s>%O6!t\$;!}[%!#UI$!#;r%9!#;r&:!sF$2!w[$!tD%WQ2WO3eQ2Pg01b?S2^!|/%!#@t'2P!sH&!wH%2Q!w&+Q2U!w',!uv&2Q!#BA'2QQ2Q!uG2:Q2RO3S2_!u6/:!|'/!tF,QQ2_O3en0112801020101!u3$8!},+!xq%9O!}4,f0O6i2<1E!sP$<i2=1w!tp$=!#6X%O1Q2Ef0O6!sG%!t<'?!#:q02AO3!uk-@!uk-F!uk5@!uk,@Q2@!uk26Q2BO3S2`!uk/6!#;7-!uk,@Q2`!uk;!z#$!u,1!#43$2<Q1QQ2!#:;?Q2!#:<,S2a!~R3b!u$/4!t#'7Q1Q!#@_$!#;;;5!s}/c!s}3dO3!#79%!~G05Q26O3!vs,!#D}2f!#JK:S2!vy2!#E_32C!sa:!#4?,26Q!#4;:!#FV3!#>H,f0O3!#L3;!#>p-2e!#6@&!#4oE:O2S2ff0O4!y{-e!#6Q1@!#W<%!#UA5WO4S2gQ1YQ1Zf2O1O1S2h!sU$\f3Q1`O2S2i!sZ$!#Y-%!s+$3S2j!#Xx4O3S2k!{D,2g00lZS2lQ!#\I$Q2l!vF'!t_:!#5w$<O2S2m!ti&nQ1Y!#>e'\Q2m!tb&o!tb/S2p!te%!tb5Q2kO3i2>1c!te$>!tJ'!tV10Q2nQ!un%!sq>!vs90Q2gQ!v,9!#8Z'!~f%n!zq-!um34f=O2S2qQ!#`4$1O2S2rO4!#344n!#34+nQ2n!#341<Q2g!#8-0<!xT&!#8/%!#9e+1Q1[!sr&1Q1[Q1[O3!t{'0Q1<Q2i!wQ%s!s6$!#E:,\f4Q1]f1Q1_O2S2tO2S2u!u6%v!#Cm+!#EE$s!#EE+sQ2sO3eQ2og01>[S2w!yx$f<O3!#EH+o!sK$!#EH&v!tI'!#EH&!#az$Q1af3Q!#a^'S2xO!u'%g!x~'y!s/%!v9/>Q1\f5Q1]f!#b<-!sP'!#Ew4!ub'!t?'2!t?/zO2f>O2S2{!v;51Q2xO2S2|!#?D$}!v13{!v1,{Q2!#UZ$\!#F'$>O2Q2zO2S2~Q2wf0Q2zf>!v=/~!sW$!v='}!v=3g!um5@Q1\f2!u:&4Q!#e32g!uu;!zb5Q1ff@O!#Ea-30!{8<c!#4M$AO2S31Q1dQ1ZQ3!s@$e!tJ%!sk'!{H/!w<+cf0!sZ&!v5$@O2S32O1S33!sf$S34O2!tZ%!#A7&1T!t~6cf!tI&f!tH,!#B^$!u9,5!uo,2Q!#4Z$0!#4Z/!s|:f0!sw8Q!sw+>!}h&30!}h+30Q30O3eQ33g00n2S36!uT%O6Q1cQ32Q34O2g00oOf0f@Q34!xj%!x<0!~>2@Q!#id-O6i2?2w1!tP$?Q2|O!#65$Y!zR$!#>@+i2@2w0!sL$@Q2u!sL&qQ2t!sL/!#A1%2hO!#?+$<!#EV&102111200!#6H5!#GG5;O2S37Q1WO4Q1[!#7q%37Q!#m1'!#9R/!#6x@:Q1i!#B<%ZQ2fO1Q36!#;N$!vH1:Q!#Fh2:!#Fh/8!s+$3!#Fh11!#Fh322!#An4!#>t3b!#=oE4!s^6d!#@7:38!#Dp/a!|v,21!#8b4a!yx+2aQ2a!#8b14Q2cO3S39!v'/4!#BY-!#Dp+aQ39!#Dp9!uy1j!t0/2Q1s!#C183Q1z!#C1B!#l483:!v[B!#SI/F!#aO$!#SI$38Q!#Dz/10!t4;!#Pu-z!tn6!x]9!tf-5!#C\$!t'8!sN0Q3:!#C\M8O2S3;!#C\0!v/19!s0%!#A{$2gQ1kf2Q1lO2S3<!su$n!wv$6S3=!#sL4O3S3>!#6u5m!tG%?!#6U,@!#C0>:O!#R%$S3@!uO&!tD&!tA5Q!t?+:!s{'!#3?23@Q1<Q3<f9!~t&!ss=!v#90Q2gQ!uf9!#Bh03!#NP,!#Bh5;O2Q!#B[73!#Ni+3@Q3@!#QV4!#7C1:!#B[:0Q3?!#>E'3?Q3?O3!tV$!#`s,0O!#IU$3A!wV'!#`s+1O1!#6T$B!#?D13A!s},AQ3A!tq$Q!#<5$:O2O1S3CQ2I!s4&!#?>&3C!sQ$!tM&3B!xo,!#`i0!tJ$2O!#`iJ2LQ!#_p,<!tM%D!#_p$<!#_p33D!#_pQ>O2S3EO1S3F!x523E!#=y-G!#]f<>Q!#^|N?O2S3HO!{r33H!t</I!t<=?Q!#^\<>!#^\+3J!z]+f!sf2!#^\\@f!~U$KQ3K!#45KCO2S3Lf0O4S3MQ!#^GDD!#^G%3NQ3N!#^GCEO!#^GI3L!#^G-!#^B;3MQ3M!}I2C!#>D3C!#^-]3JQ3JO3eQ3FQ2^!z@%!#<&'3F!sC&!#3j%G!x3+Q3I!#3Q4G!#3Q+GQ3G!u-2>!#^%$3O!u1/>!#^%73GQ3O!#^%H=!#^%1!#Cl,@!#3\%O1!#35%1f;!sM6=Q3<!#D;a9!xe&Q!#9^%!#84G8Q1o!#AH%kQ3;Q1lO2g00bUf!sB$l!#GN28!xf48!#D+W1x!#D+4p!t7/2Q1t!tg$!wE?3!up%1O!$<d+!s}3g01c^S3Pf2Q1=O!#O$/0Q3P!sd&3O3ei2A1g!u5$Ai2B1s!s1$Bi2C3gzh!s3$Co").
Qed.
#[export] Hint Rewrite gzsw_deflate_hcrc_state : gzsw.
#[local] Hint Rewrite gzsw_deflate_hcrc_state : gzsw4loc.
Lemma gzsw_deflate_name_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_name_state gzh (set_gzhead s g) = gzP g (deflate_name_state gzh s).
Proof. intros; cbv beta iota delta [deflate_name_state]; gzsolve3_4 g. Qed.
#[export] Hint Rewrite gzsw_deflate_name_state : gzsw.
#[local] Hint Rewrite gzsw_deflate_name_state : gzsw4loc.
Lemma gzsw_putShortMSB : forall (s : deflate_state) (b : Z) (g : Z),
  putShortMSB (set_gzhead s g) b = set_gzhead (putShortMSB s b) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "##-^p%1p'2g001HS10g002hS11Q11g003FS12Q!s<$8iS13g010mS14f2g01NJS15f1g00D^S16g012FS17Q!s%$g00EaS18O1!s$%S19O2S1:O2f0O2S1;!s|%5>S1<Q10f0Q13Q14f3Q15f2Q!sT%=O2S1>f1O2S1?O3i201dpB012!t_$OS1@Q10Q1;O2Q!sl$Q1;Q1;O3eQ14Q13f!t:&AQ1:O2S1Bg01>[S1Cf2Q1:f0O3O6!s_'B!s_$Q!ud$Q1?!s+$!tg'0Q14f0g00BfS1Df4Q16g00E<S1EQ!s%6!uj+!ur,FO2S1GO2S1Hi211spB2121!ui&4Q15f3!ui$O!tM%H!sF%f2O2O3!ug%!s>$!sD%!s[$0Q1Df3Q!t$%IO2f2O2S1J!u-0!sO$1Q1GO2f3!sq/!vU%J!vU,JQ1J!vU,0f!tW$IO2Q1Cf0Q1If2O3O6i221w!sj$2Q1>O1!sU&3f1O2Q1=!xI$6i231E!u6$3!t+%g01e>S1KQ1A!sO%3Q1Kf2f1!xy%O3ei241g!s~$4i251b!s1$5!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_putShortMSB : gzsw.
#[local] Hint Rewrite gzsw_putShortMSB : gzsw4loc.
(*              deflate_trailer through one stage (gzsw4_t1: the wrap-dependent bytes, its first two lets, a stretch of
   Deflate.v's text): the rest is a short walk (the whole-body walk was 8.4 s cold, 2.4 s on gzsw4loc alone). The
   stage's own walk in sentences: the st let, the wrap test, then each branch (the 2-branch's ten lets cut after
   five), the steps the one-sentence walk took *)
Local Definition gzsw4_t1 (s : deflate_state) : deflate_state :=
  let st := ds_strm s in
    if Z.eqb (ds_wrap s) 2 then
      let a := cs_adler st in let t := cs_total_in st in
      let s := put_byte s (Z.land a 255) in
      let s := put_byte s (Z.land (Z.shiftr a 8) 255) in
      let s := put_byte s (Z.land (Z.shiftr a 16) 255) in
      let s := put_byte s (Z.land (Z.shiftr a 24) 255) in
      let s := put_byte s (Z.land t 255) in
      let s := put_byte s (Z.land (Z.shiftr t 8) 255) in
      let s := put_byte s (Z.land (Z.shiftr t 16) 255) in
      put_byte s (Z.land (Z.shiftr t 24) 255)
    else
      let a := cs_adler st in
      let s := putShortMSB s (wrap32 (Z.shiftr a 16)) in
      putShortMSB s (Z.land a 65535).
Local Definition gzsw4_tr (s : deflate_state) : deflate_state * Z :=
  let s := gzsw4_t1 s in
  let s := flush_pending s in
  let s := if Z.ltb 0 (ds_wrap s) then set_wrap s (- ds_wrap s) else s in
  (s, if negb (Z.eqb (ds_pending s) 0) then Z_OK else Z_STREAM_END).
Local Lemma gzsw4_t1_gz : forall s g, gzsw4_t1 (set_gzhead s g) = set_gzhead (gzsw4_t1 s) g.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "##cxp%1p%2p'2g001HS10g002hS11g003FS12g00lZS13g00ijS14f1O1Q!s5$5>S15Q13f0Q14f2O1O3i201cpB0120g008OS16Q13Q!s\%O2Q!sV$!s5&!s<'3eQ14g008iS17f1f0O2S18O1S19g00n2!s9%O6!sc'9!s_+Q12!su&2!tb$!sH$0f0!tm&XS1:Q!uG$6VS1;g01fWS1<Q17f4f3O2O1g00D^S1=g012FS1>g00EaS1?O1O1S1@O2S1Ag01_=S1Bf0O1Q11g01goS1C!u8%1g010mS1DQ17f6f5O2S1Eg00BfS1Ff1Q1=g00E<S1GQ!s%6!t6$!s$,S1HO1S1IO2S1JO2Q10Q1Df0Q1Fg01NJS1Kf2Q1=Q1>!s%'!sg&S1LO1S1MO2Q1IO2!sa0Q1Kf3!s\'L!sT%N!sO;4!t,1!tq1S1O!s^7f4!s:$S1P!su45Q!tb+S1QO2S1R!sH26Q!t[+S1SO2S1T!sH27Q!tE-S1Ui211spB2121!s+AS1V!s/%i221t!s1$2i231a!s1$3Q!x@/e>S1WQ17f5f4O2g00A8S1XQ1Kf0!to$O1S1Y!uU&W!ul%1!vI$G!s%:H!xH1!v]%Z!u9%[!tt-3n010!s#$20101i242s!tz%4Q17Q14f3!{@&:!tK$;Q1<f4O1Q!z[%\!u<,Q!zQ+Q1Df6Q!yX+V!t=-2!ur3Q1Wf5Q!uR+!ti>!tc%f2O2O3!~?%!te$2!sk$<!tu%1!}7$:Q1;f0!tp$Q1\O3i251z!sY$5Q16!sF%!sY+!u=$]!~x&:Q1]Q1]!~p$!}]$3!t>$1S1^g01iK!s6&6!t5+Q1^!t6&]!~l&:Q1\!s+$5!uG$:!~n&B!#3$$!vD$!ty'!}j$7f6O2S1_!vN@S1`!si/WQ1E!vR:S1a!vU1!x4$!x&-5!uk&!ta:f7!tWBb!tW0f6!tV<c!tV1f4O2O3i261b!wQ$6!vF'!vI6!t\'C!z$%!vI'8f7O2S1d!yqD3!vF,_!tn$S1e!yuC!vF+!tQ<f8!tGMf7!tF&f!tFCf5O2O3f0!zX$1!v{&O2S1g!v6$!s8'!s?'3S1h!s<$6!tm,!z{&!t|,!s<%3!s9$!t~%7Q1Df9Q1Ff!#5B&iO2f8O2S1j!sG$!#:V&!sO$:Q1Ff3!sO&kO2S1lf9O2S1mO3i271d!x0$7!tS$0Q1j!tO&0Q1jQ1j!|L$!ww$9f8O2Q1iO2S1ng01>[S1of9Q1if8O3!|U&0Q1n!s\$!tz'm!t_00Q!#7Z%!#7>$U!s+$!#8G%6!#9;87Q!#:$<8!#8>-p!sE49!#8;+S1qO2S1r!x%-!s+<S!#8`&!v_&;Q!#:''!s?&f:!#4f'7!s>$!w^-!#;C,!#:L+tO2f:O2S1u!wf51Q!#:k$vf;O2S1w!t#,!wW%u!wW,uQ1u!wW,0f:O2Q1tO2S1xQ1of0Q1tf:!wR/x!sW$!tn'w!wR3!w+0!vh,y!w/7!vh,zO2S1{!x%/7!we<!x%<9Q!#>v<:!t</|O2!wuC}!wu02!#>K+!tL2!sN&f<!x+;Tf<O2S1~!wk8yO2S20f=O2S21!wk3~!wk,~Q1~!wk/<O2Q1SO2S22!wk&Sf<!wk-22!sW$!tU&21!wk3r!w0/8!v4%23O2S24!vr5M!vr>!w6<;!#AK-!w,<25!w,3!}$&!s?'f>!vv;{f>O2S26!vv8qO2S27f?O2S28!vv226!vv+26Q26!vv/>O2Q!zJ$29!vv&zf>!vv/9!sW$!vv'8!vv3!vp&9!vp&:!vQ7!}x+2;O2S2<!vW5!vs<<!vsAS2=!vm3|!vm&!s?&f@!vm:24f@O2S2>!vm72:O2S2?fAO2S2@!vm3>!vm,>Q2>!vm/@O2Q!ym%A!vm%23f@!vm/A!sW$!vm'@!vm9!v4&!vV,B!v77!#3q'2CO2S2D!sH2=!vY;S2E!~I4f:!wF-!sF'fB!vZ;<fBO2S2F!vZ8!sA$Gf!tc$H!vZ3F!vZ,FQ2F!vZ/BO2Q!y8%I!vZ&;fB!vZ/I!sW$!vZ'H!vZ==!v;/J!vZ4>!#5p,2KO2S2L!v8'M!v84!w3&!~q1!sN'fD!v@;DfDO2S2N!v@8JO2S2OfEO2S2P!v@3N!v@,NQ2N!v@/DO2Q!x[%Q!v@&CfD!v@/Q!sW$!v@'P!v@=?!uy/RO2S2S!up8>!}R3!sN'fF!up;LfFO2S2T!up8RO2fG!s`/!uj%T!uj,TQ2T!uj/FO2Q2KO!#8D%2KfFO3O6i282w8!sk$8Q2OO!#G6&1fEO2!w#$f0O6i291!{2%9i2:2w7!sW$:Q2G!sW-CO2!zr$f0O6!sR';2w6!sR$;Q2?!sR-AO2!~z$!sR/<2w5!sR$<Q27!sR-?O2Q1q!sR1=2w4!sR$=Q20!sR-=O2Q1y!sR1>2w!vD%>Q1v!sR-;O2Q1Q!sR1?2w2!sR$?Q1l!sR+:f9O2Q1k!sR1@2w1!sR$@Q1Cf5O1O1!sA'A2w0!sA$A!#I0%!sA'!wc&1`!x8$b!#L#$eQ1gQ!#HI%!xl'1ff6O2S2U!xl3Wf8Q!#Tl$1!#Tl&2VO2S2Wf7O2S2X!y%3U!y%,UQ2U!t=$eg01jhS2Yf7Q1Yf6!#C'-e!sK$!{a'X!{a3!#Ux%3Q1ZO2S2!s'$[!{Y-Wf9!tn&2!tn&!{V&!sK&f8!#=,:!t$&2!t$&\!#Jc%2]!uy51Q2ZO2f9!{g5]!ud,]Q2!#St$W!{g%8O2Q2\O2Q2Yf0Q2\!#JF$!x0&2WO!#O;$dQ2V!xV/!x5@a!t^$c!x5&n0112601!#VR,6Q1A!yJ/B1w!sw$B!#b3&1Q14Q17f2f1O2O1!sR,!t1%g01lIS2^Q18O!v~$2^f1!sM$2O3ei2C1g!sv$C!s+$1o").
Qed.
#[local] Hint Rewrite gzsw4_t1_gz : gzsw4loc.
Lemma gzsw_deflate_trailer : forall (s : deflate_state) (g : Z),
  deflate_trailer (set_gzhead s g) = gzP g (deflate_trailer s).
Proof.
  intros s g. change (gzsw4_tr (set_gzhead s g) = gzP g (gzsw4_tr s)).
  cbv beta iota delta [gzsw4_tr]; gzsolve3_4 g.
Qed.
#[export] Hint Rewrite gzsw_deflate_trailer : gzsw.
#[local] Hint Rewrite gzsw_deflate_trailer : gzsw4loc.
Lemma gzsw_deflate_zlib_header : forall (s : deflate_state) (g : Z),
  deflate_zlib_header (set_gzhead s g) = gzP g (deflate_zlib_header s).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "#$4%p%1p%2p%3p'2g001HS10g002hS11g003FS12Q11g01mbS13f1O1!s5$05>S14!s@%o<S15g00MKS16g01o\S17Q!s9$BIS18f0g00D^S19g012FS1:Q!s%$g00EaS1;O1O1S1<O1S1=O1S1>O2Q19Q!s8%?O2O2Q!s:%5Q16Q!t%$Q18Q13f2O1!sA&!sM,S1@O3i201zpB0120g008OS1AQ11!sh61!sh8BO2Q!uT$Q1BQ1BO3eQ13g008iS1Cf1f0O2S1DO1S1Eg0211!s9%O6!s['!t52E!t14!s{$Q!vy$Q1@!s+$4g00;cQ!wE$<CS1FQ11O1O2S1Gf0!w:&XS1H!w:%4DS1Ig014aS1Jg015>S1Kg016WS1LQ1Cf4f3O2S1MO1O2g0183S1Ng012kS1OQ1MO1S1P!w+$:Q!wH'QO2S1RO2S1Sg00P]S1TQ!t>$Q1NQ!sT'g00E<S1U!s\&O1S1V!wv&;O1!sV%g006VS1W!s[$!sD$Q!sG$!s['S1Xn010!s#$20000!s4?S1Y!sy$22PS1Zf1Q15f0!s}$S1[O2S1\!tp$!tF'8S1]Q1Wg022mS1^Q1Cf6f5O2S1_O1Q1TO!yJ$Zf0g024IS1`O2S1af!tC2!sy$6f0!x,$!u0%!s%+!un&O1S1bO1S1cg025eS1df0Q1cO2O2O2S1e!wn%e>S1fQ1Cf8f7O2S1gf0O2Q10!u#$0Q!tz$Q1^f0!tk+S1hg01_=S1ig00ijS1jf0O!}-%Q1ff1g00A8S1kg01NJS1lf0!x6'=!td%m!sm%n!t7&f!}6$BfS1of1!uD4!s%8b!uY'!s$3S1p!uU%qi211spB2121i225adler!s5$2!vj0100S1r!{<%g6S1s!t[$hOS1tQ!uO%g026ES1u!s~%v!sQ%Q;S1wf0g019hS1xO2S1y!s@$1;CS1z!vM%!vc%G!vc%g00?]S1{!vh0|g00<eS1}!sS$!|`%g01<^S1~!t+$>=S20!xA%2g00T!#53%TSO2S21O4Q!sa0!u2$=ES22!}R%4!zh223!v/%S24!s/'5!s/'6!s/'7!vS'36head!vT&3!s+/i24;level_flag!w+%!sx%3g00UbS28!ta+!#5m63!#5'5!|3+Q1IQ1JQ1KQ1Lf4O1O2S29!~@$Of4O1Q1Q!wP$2:Q!~]0!sC&!~J4!z~$!sC/QQ!~<P2;!sk$!}{,!{z,6!}g-!}X9e!{z&8!|d'!v|'!vr5!vc/O3O3!#8k$!sf$!v:%L!vU%1Q14!tW$!vD&!t$%RO2Q2:!s\,!sY%O!sY4!vh$f0!vc&!sY0A!s|/!t=&O2!vz&3!w?-<!#9s%HQ2<Q2<O3eQ1OQ1Cf3f!sF$=O1S2>g01@9S2?!s<%O6Q1LQ!sA%@g01AW!s>,!uE0Q2@!tC%2>!t?+A!t4$!uK$HQ2:!sU$4!wV+f0!xw2Q1Cf5f4!|p$2B!#70$2C!y+5!sB&!y$ES2D!xJ3!zg45!vK-5!vK+!za35!zD&S2E!zd85!zdLS2F!s73GO3i251b!x?$5!vG'!vJC_O1S2H!td&I!vD6H!|FX!t>:!|B%!t:$J!ux86!}^ZO3f!{&%!}I%!uk'TQ1T!z_$!{w'5!{w0N!#=@%Q2J!{o22E!{L,EQ2EO3eQ2BQ2?!yq&!zv'2C!sC$!z['J!w76!u\5Q1Cf7f6O2S2KO1S2L!v1&M!ul7S2N!z<9!vn$7O!#5K=!sC'S2O!t$9P!vc3!yR'!u>%!uAHg!t3+Q!w{E!sq?f8!sp+R!spE!x_/!sr%!xd,!t&'!s>&!xn/7!xn0W!xn+R!xn3O!xn,OQ2O!xn$LQ2?!x#%!xn,M!sC$!xn'R!vS6!w?7S!uo09!{[>!wZ,R!wZ02SQ2S!u{/Q!uv,QQ1Q!ul$!s@%X!s@,XQ1XO3en01125!t1'pB2!t/$Qf0O6i261E!s8$!#JL&2NQ2P!s[,1!s[$1!s['If0O6!sV1DQ2F!sV;1S!sV4!v$%2A!#31/2>!{=:!s?+!#4>VQ2<!#4?23!|O?3!#4<[!z0&!#>|%4Q!#M;%Q1Zf3Q1[O2S2T!us,!#?9&Q!~n%U!#DO&2V!#?@5S2W!sZ$!#?C%Q1Cf9f8O2!#?JJQ!#B|,4Q2G!tv$!t[6!|:%!tW&X!tW8Y!tW/f9!tPK!#@n1!zd%Zf2!v7&Z!zn+2ZQ2ZO3!sF$!}x%^!}x2]!}{&!tu&[!u4,8!u4-\!~<3X!~<,XQ2X!~<$Ug027_S2]!~A3V!sH$!~A'\Q!~A5!u2$`O2S2^f2!z78!te+9!te+Q!sS5S2_!~N,!t7%!t:63!t:$f3!sb3`Q2`!~p-2^!vf,^Q2^!~p+f2!s?'f2f2!~m;!zR+!#80$!vh&a!~M5WQ2Y!#V'+!|u%\Q!#Ri$!v2$bf1!ty3c!x1'!{}'!{3-;f:!{3%S2d!yd;!{&/8Q2_!sj/f;!sc%e!sc;!z=8e!#5{+eQ1e!z3,0Q1CQ2ef:O2S2f!s6$4Q10f!s>$1ff<f1O2S2gf;O2S2hO3i271d!t-$7!t'$0Q2f!t'&0Q2fQ2f!z,$dg01jhS2if;f0f:O3!z/&0Q2d!sJ$!tL&2h!tB'!vJ$!uI,!uz/<Q1ff=!xG%!sH,!u_+7!si$!|P'0!|P/!|A/1!xW-j!#J82h!|A+1hQ1h!yd$^Q1Cf0f<O2S2kO1S2lQ2]!s7%!#IP+!t+$2l!t$+m!sd$!|]'j!{I'!#Vq%f0Q1iQ1jQ1Cf2f>O2S2nO1S2oO1S2p!y<,3f?O2S2qQ!#VF'q!xX-2S2rQ2n!z5-10!ww%!#W}02!}D,!tD$f2O1O1S2s!ya&3!t,<t!}r0100S2uf>O2!}v,j!}v-!uS32q!t6%v!uG,4f@O2!t=$S2w!t@5Q2q!uD:!s{'f3!sz%x!u2&4!ss&y!ss5!#3B/100f?O2!#3@$2g00lZS2z!v'&Q2z!{}'i!yO$2xO3i281c!u]$8!#3r&s!#3r+sQ2s!{H$og00n2S2{!x7%!#b]'2p!sH$!#;i&x!zK'0!~j&!v,$5fAO2S2|!wG:!ut$!ul$4!#\j,5!sT:f@!w_+0!~61yf@O2S2}Q!~645Q1kQ1lf1Q!#]G%2~O2S30!tf$31!|h,!~A%}!~A,}Q2}!uw$wQ2i!wM$f@!~=/w!sF$!tS&31!tI0!#^N$Q1of3Q1pO2S32O2S3!#ZW%!ti&6!ti&2!ti&!ui%!sK'fB!uc+!~V+!uK'!t$$2!t$&4O2fBO2S35!ut51Q32O2fC!sq/!u_$35!u_+35Q35!~f$!wx$0!ss%6Q34O2Q2if0Q34fBO3O6i292w6!sn$9Q30O!xS$2|Q2~O2!#9G+i2:2w5!sL$:Q2xO1Q2v!#9e10Q2r!w~$t!|z%e!wE'n!wE,nQ2n!#EU01!#:s5Cf1f=O2S3!#@t,38!t=4!#36$2m!}n'k!z+,Q37!z[;2k!}b6rf<O2!xf+!#4:'2j!{/&1!{/-2!{/;1!#3{139f=!sO&!#8p,!#`[%!#8p->Q2u!sB/!#8j4!tb%sf0Q1t!#7#%0f>O2S3:O1S3;Q1uO2S3<O!~+$Q!yI2sf1!s^%!#9<$!#d]$3=f?O2S3>!t:,2Q!#3b$0!#3b+!sg/f0!sb&f?O2Q!s_+!#3n$!sO%v!tc%?!zF,?Q3?O3eQ3;Q2{!u'%O6Q1sQ3:Q3<O2S3@g00oOf0f>Q3<!}B-3@!sa$!}B'>!vg35!vg5@Q1sf2!ub&2!ub+!sU/!vz;!#3s$3A!vZ3wf1Q1xO2S3B!#3d$C!}'3A!uc,AQ3A!{_$w!wh%@O2!sc&Dg00bUf0f@Q1x!u[/D!sY$!u['C!u[34!u[5BQ1wf!s~%!sI/!uO;zf0O1!~]%E!uS3zf1O1fCO2S3F!uM3E!uM,EQ3E!uM$zQ36O1S3Gg01C8!#3\$!uA,G!sM$!uA'F!uA33!uA5DQ1z!wn%!sF,!#AO7{!#AO:{!#AO-3H!#AO2|O!#AO'|Q1|!u;${!wb%D!sY%Ig00XT!s6&!#AN03I!#?f'|!#AK'3!#>v'G!s/$!uT$!#lW-Q1~!#AV$FO2S3JQ!#m:'S3KQ21O4S3L!sX23JQ!#m,'S3M!#Kk1!vN-F!tA%!us,!#AZ-!tS2f2!tI/N!tI&O!#nT12!tH/!#\a3!#Ag'!ul&!uoG3fGO2S3Q!tL,!tI&R!ul3Q!tJ/S!ul=!t>=f3!uZ/TQ!#q,53Q!#q$9O3!#B4%!uG$!t#1CQ3N!x-%U!u3&V!sL$!us$3Rf0O3i2;1p!v<$;!{X'U!{X+!#rY2!tg6!t3$TfG!v=&!}40GQ3V!zw&GQ3VQ3VO3eQ3Kg01D[f2fF!ul+3O6!y613OO3S3Wg00W6S3X!s@/!xq%!{J&GQ3LQ3W!#_f&GQ3M!uX-Sf!#]r&;!t_'M!t_,MQ3MO3e!tG2PO3S3YQ!tB/!yt/!tF,MQ3Y!#>B21!#>B0!}Y$1fEO!{F,!#?q-<2w8!tl$<!#4q%O1Q1z!sZ%C!sS3=2w7!sS$=Q3BO1!#7B%1fA!#7B%!sR,!sL$9Q3=O1Q1s!sL%?O2S3Z!#<d%3ZO!#9I&!s\2:Q39O!#Sh$0Q38!#?x%37!#?x,2n!#?x:37!#Ih1!u4->2w4!t0$>Q2gO!#HO&<f;O2f1!#C#0?2w!wz%?Q16f1Q18Q1cQ1df1!$#A'O1!sS'@2w2!sS$@Q2cO!#Ur'aQ!#Uh4!t2/A2w1!s]$A!#X;%5f!#_l$!t&/B2w0!sK$BQ2;O1Q1Y!si/C1w!sC$CQ1@O!$/}5!#6;$1O!$0n6!#D11Gg029@S3[Q1DO!#9O/0Q3[!y/$3O3ei2D1g!tB$D!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_deflate_zlib_header : gzsw.
#[local] Hint Rewrite gzsw_deflate_zlib_header : gzsw4loc.
Lemma gzsw_err_return : forall (s : deflate_state) (err : Z) (g : Z),
  err_return (set_gzhead s g) err = gzP g (err_return s err).
Proof. intros; cbv beta iota delta [err_return]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_err_return : gzsw.
#[local] Hint Rewrite gzsw_err_return : gzsw4loc.
(* MANUAL (zd/gzsw/gen/manual.v): deflate_core_g *)
(** deflate_core_g reads gzhead only through deflate_gzip_header_g: its copy calls the header's copy *)
Definition deflate_core_gz (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
  if deflateStateCheck s || Z.ltb Z_BLOCK flush || Z.ltb flush 0 then (s, Z_STREAM_ERROR)
  else if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb flush Z_FINISH) then err_return s Z_STREAM_ERROR
  else if Z.eqb (cs_avail_out (ds_strm s)) 0 then err_return s Z_BUF_ERROR
  else
    let old_flush := ds_last_flush s in
    let s := set_last_flush s flush in
    let '(s, r) :=
      if negb (Z.eqb (ds_pending s) 0) then
        let s := flush_pending s in
        if Z.eqb (cs_avail_out (ds_strm s)) 0 then (set_last_flush s (-1), Some Z_OK) else (s, None)
      else if Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.leb (RANK flush) (RANK old_flush)
              && negb (Z.eqb flush Z_FINISH)
      then let '(s, rc) := err_return s Z_BUF_ERROR in (s, Some rc)
      else (s, None) in
    match r with Some rc => (s, rc) | None =>
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_gz z gzh s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_extra_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_name_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_comment_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_hcrc_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end end end end end end end end.
(*                        (P2 base speed; proof-only;         's DeflateGzSw2 stage method): the walk over
   deflate_core_gz's whole body in ONE gzsolve3 was 16.4 s cold (3.4 s on gzsw4loc alone; gzsw_core_gz's paired walk
   8.8 s). The body in stages: gzsw4_c0 .. gzsw4_c7, each the stretch of the text after one
   "match r with Some rc => (s, rc) | None =>", with the next stage named (gzsw4_g0 .. gzsw4_g2: deflate_core_g's
   head, whose header step is deflate_gzip_header_g); each stage's lemma is a gzsw4loc rule for the next walk *)
Local Definition gzsw4_c7 (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end.
Local Definition gzsw4_c6 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_hcrc_state gzh s in
    match r with Some rc => (s, rc) | None => gzsw4_c7 s flush end.
Local Definition gzsw4_c5 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_comment_state gzh s in
    match r with Some rc => (s, rc) | None => gzsw4_c6 gzh s flush end.
Local Definition gzsw4_c4 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_name_state gzh s in
    match r with Some rc => (s, rc) | None => gzsw4_c5 gzh s flush end.
Local Definition gzsw4_c3 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_extra_state gzh s in
    match r with Some rc => (s, rc) | None => gzsw4_c4 gzh s flush end.
Local Definition gzsw4_c2 (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_gz z gzh s else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_c3 gzh s flush end.
Local Definition gzsw4_c1 (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_c2 z gzh s flush end.
Local Definition gzsw4_c0 (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
  if deflateStateCheck s || Z.ltb Z_BLOCK flush || Z.ltb flush 0 then (s, Z_STREAM_ERROR)
  else if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb flush Z_FINISH) then err_return s Z_STREAM_ERROR
  else if Z.eqb (cs_avail_out (ds_strm s)) 0 then err_return s Z_BUF_ERROR
  else
    let old_flush := ds_last_flush s in
    let s := set_last_flush s flush in
    let '(s, r) :=
      if negb (Z.eqb (ds_pending s) 0) then
        let s := flush_pending s in
        if Z.eqb (cs_avail_out (ds_strm s)) 0 then (set_last_flush s (-1), Some Z_OK) else (s, None)
      else if Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.leb (RANK flush) (RANK old_flush)
              && negb (Z.eqb flush Z_FINISH)
      then let '(s, rc) := err_return s Z_BUF_ERROR in (s, Some rc)
      else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_c1 z gzh s flush end.
Local Definition gzsw4_g2 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_c3 gzh s flush end.
Local Definition gzsw4_g1 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_g2 gzh s flush end.
Local Definition gzsw4_g0 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
  if deflateStateCheck s || Z.ltb Z_BLOCK flush || Z.ltb flush 0 then (s, Z_STREAM_ERROR)
  else if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb flush Z_FINISH) then err_return s Z_STREAM_ERROR
  else if Z.eqb (cs_avail_out (ds_strm s)) 0 then err_return s Z_BUF_ERROR
  else
    let old_flush := ds_last_flush s in
    let s := set_last_flush s flush in
    let '(s, r) :=
      if negb (Z.eqb (ds_pending s) 0) then
        let s := flush_pending s in
        if Z.eqb (cs_avail_out (ds_strm s)) 0 then (set_last_flush s (-1), Some Z_OK) else (s, None)
      else if Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.leb (RANK flush) (RANK old_flush)
              && negb (Z.eqb flush Z_FINISH)
      then let '(s, rc) := err_return s Z_BUF_ERROR in (s, Some rc)
      else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_g1 gzh s flush end.
Local Lemma gzsw4_c7_gz : forall s flush g, gzsw4_c7 (set_gzhead s g) flush = gzP g (gzsw4_c7 s flush).
Proof. intros; cbv beta iota delta [gzsw4_c7]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c7_gz : gzsw4loc.
Local Lemma gzsw4_c6_gz : forall gzh s flush g, gzsw4_c6 gzh (set_gzhead s g) flush = gzP g (gzsw4_c6 gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c6]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c6_gz : gzsw4loc.
Local Lemma gzsw4_c5_gz : forall gzh s flush g, gzsw4_c5 gzh (set_gzhead s g) flush = gzP g (gzsw4_c5 gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c5]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c5_gz : gzsw4loc.
Local Lemma gzsw4_c4_gz : forall gzh s flush g, gzsw4_c4 gzh (set_gzhead s g) flush = gzP g (gzsw4_c4 gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c4]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c4_gz : gzsw4loc.
Local Lemma gzsw4_c3_gz : forall gzh s flush g, gzsw4_c3 gzh (set_gzhead s g) flush = gzP g (gzsw4_c3 gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c3]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c3_gz : gzsw4loc.
Local Lemma gzsw4_c2_gz : forall z gzh s flush g, gzsw4_c2 z gzh (set_gzhead s g) flush = gzP g (gzsw4_c2 z gzh s flush).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "##PQp%1p'2g005XS10g0000g001HS11g002hS12Q12Q!sA$5>S13!s1%6VS14g003dS15g008iS16f3f1O2S17O1g02:_S18O2S19Q14Q15f3O1Q!s8%:O3f!sd$FS1;!t,$5f2O1!s0$3Q10Q14f0!sR$Q1:O3i201zpB0120g008OS1<!sK%!s^+!s|$=O!se+=Q1=O3eQ15Q16f2f0O2S1>O1S1?g00:D!s9%O6S1@Q1@i211bn0112100020000!tV+Q1?!t,&A!sz$Q1;!s?$:!s+$3g00;cS1BQ!vM$<CS1CQ12O!u}$D!sI$Df0g01T`S1Ef6f!t^$4f2O2S1FO3S1Gg00<eS1HQ11Q!sc&Q1Fg00=ES1I!ss%4S1Jn010!s#$2!wj&UbS1K!sY'f2!t;%!v3&4!v3&Q!tC%f4O3S1LQ!t40f4Q!t--M!t-1S1NO3O3!w;$1!ud'!v4%!uM+Q1Ef7f6Q16f5f3O2S1OO3!t21Q1O!t3/P!t31Q!u6-3!s|2f5!sr3f5!sq/Q!sq1O3O3f!tq/Ef0f6Q!t`%!t40!s?$f5O3!sY$6!x>$DQ!vh1Eg02<:S1R!vY'SO3S1T!sO$3!tt&!s{1Q1R!s|,i221p!vY$2Q1S!s\$B!v303!tA24f0O3S1UQ1U!u=%!sR-!tm%!vs16f1f7O2S1Vf0O4S1W!th-f0!w}&2!sV%!t<'!sh32f8O2!se%XQ1X!tF%2Q1<!sT83f9O2g00T1Q1!|J%4O2!}I%f0O1!s]9V!ww,O2i231on10112300021012!|w'DQ1WQ1W!}h$!v4,7!xn21!t|%YO3g00W6S1Z!sQ,!sC%O6!ta$3i241d!s1$4!s?$2n2001122000121124123S1[pB2!vF$!tQ%TQ1T!tQ$!x<$5Q1FO3g02<ZS1\!s8$!}o$4O!yJ=>FS1]!yJ'^O3S1_!yJ@]!yJ,!wy'^!sW$!th2_Q1_!th']!th&Q1\!s3$!tc'!#4n,10!yz+G!tt2LO3!so$!w>+P!td2Q!{}1J!u6+Q1P!yq/!x^%JO!tr+JQ1J!x/22Q1MO3S1`Q!wq-2!#3~-O6S1aQ1a!u39JQ1`O3e!sC&1!sC%!v8$1Q19f0O6i251E!s8$5!#4J-Q1AQ1Ef4f3Q1>!#4B4>!tO,!#4?<0!sq'=!sq&f2!#4@32!so;O3!#8x%!y<01!sy':Q1E!x$$3!sy43!sy;S1bO3!wT'!#3U$2O2S1c!#3c2cf0!s3%!s1&!t,%2f!~K&dg02>fS1e!|C$5O3i261ri272rc!}U%6!}U'700S1fi281xi291s!|T&8!|T$0129126!uV$2f2!tT4Q1NQ1f!sY7!{U/b!uH$!#5t3!uK5!ze0f0O3!uZ0dQ1ef8f1f6O3!u;7g!u1>3!v_8g!u0;!#7EI6O2S1hf0O4!wz'!woD!u;$<f1f:!u;7!u8>7!sm,1!x^,3!x^%iQ1ef:f2f8O3S1j!t#5O3S1k!wX,;!w3'2f6Q1ef9f1f7O3S1lO3S1m!sD$!uD%!tB5!#8x$!#9N'nf0!t=5Q!t;/C!#:?&c!v$0n!uO,jO3S!#9-&!sm1!uq30Q1iQ!uW9!#:{'0!t;'!u#-4f9O2f1O4S1p!s|&9!vd,4f1O4!sh$<!v:'n!uz-p!#5j1cQ1nO!uI+nQ1n!#5j&2f8Q1iO3Q1Z!s3$!wf%O6S1qQ1q!#5W0i2:2z0!s}$:!#<M$!u/+oQ1oO3f:Q1l!yi-!t@+!t7%!#?5$rQ1r!zn+!xH+!up-1f;!wq's!uJ+!#?$0!uI%s!uI,sQ1s!uI,;!vG,!#<o$!uU';!#=#/0!#<zA0!#;5$S1tQ1t!v%1!#>p-112001!yF6!uJ-2f7!uJ%Q1m!yL<6!}-3l!yL9e!{g$Q1hf7O3g02@?!{u%f6!#>E$!#4A+6Q1Y!us&!s8'!ux01i2;1a!s1$;!u}21!#?y+!#>4&!#8t$9!#8t%Q17!#:b47!#8v:f0O6!#;X,cg02A[S1u!#;T%f1O4!u|&0Q!s<%f2!{J'ei2<1g!tt$<i2=5flush!s5$=!s+$9i2>3gz!s9%>!xI%o").
Qed.
#[local] Hint Rewrite gzsw4_c2_gz : gzsw4loc.
Local Lemma gzsw4_c1_gz : forall z gzh s flush g, gzsw4_c1 z gzh (set_gzhead s g) flush = gzP g (gzsw4_c1 z gzh s flush).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "##lBp%1p%2p'2g005XS10g0000g001HS11g002hS12Q12Q!sA$5>S13!s1$2C4S14g006VS15g003dS16g008iS17f3f1O2S18O1g02CRS19O2S1:g0068S1;Q15g02DoS1<g00ijS1=Q18O1O1g00P]S1>O2O!sh$?Q14Q15Q16f3O1Q19O2Q!sf$Q1<Q1=f3O1O1Q!sV%S1@O2S1AO3f4g003FS1Bg00lZS1CQ1=f2O1Q1CQ!u8$!s}$:!sq+f0!sl+O2Q1AO3i201cpB0120Q1B!ux$6!sh%2!sh-5f0!tb&@!s^+11z!s^$1g008OS1D!sS+!si+!u<32!u<-O2S1EO!t3+EQ1EO3eQ16Q17f2f0O2S1FO1S1Gg00:DS1H!s<%O6Q1=Q!sA%Ig00n2!s>'S1JQ1Ji221bn0112200020101!u?/Q1G!tf3I!v20EO3!v#$0Q1A!s+$3g00;cS1KQ11Q12O2S1L!s?$Lf0g02FKS1MQ17f4f!sB$Ng02GaS1OO2S1P!sO$1!v5+Q1NO1S1Qg02I7S1RO2!y9$1fWS1S!sC&T!t[%2S1Ug00Q;S1VQ1Ng019hS1WO2Q1Nn010!s#$20000S1X!t2$KQ!{1$<CS1YQ1!wG$!tw%!u0%!s:%O2S1Z!wj&!x{$RO2S1[g029@S1\f0!zZ$<eS1]!s\-f0g00=ES1^!sk%4!tP3_!sP%!v3$Q!sa&!w_%4S1`g02A[S1af9f8f1f6O4i231ri242rcn10112300021012400i251xi261sn2001125000120126123S1bpB2126S1c!tU01g00UbS1d!tI$!wi%!zO,4!zO74!zO0Q1Mf4Q!x$%e!x$2!sf%!ww%Q1S!s5%!wn&fQ1Vf4Q1WO2f!v84g!sl$!u%+h!u%1O3O3!|T$2!z,'0!zl$!yx+Q!ys%5f3O2S1i!tl&j!yn4i!x:+k!tp%!s9&!tq&lQ1VQ1i!tr$Q1i!ts3m!yW+Q!yR/!xD1`Q1af:f9f1f7O4!w}5!ws9n!up%!um1Q!wk%3!u\-f5!uR&o!w@35!w@15!uM&S1pO2S1qQ1Vf5!wC%5!uN3r!so$!tQ8O3O3f!w6/j!tc,oO3S1sO3f6!~i$LQ!yj+eO3S1t!s9$3!u0&sO3i271p!x5$7Q1e!sD$!#34%!t''!sf$4f0O3S1uQ1u!tJ%!sH%!t0%!|B&Q17!v~$!|I&v!t9-f0!yB&7S1wQ1D!sA$vO!t2+vQ1vO3e!t;&7!}=,1!sr%xO3g00W6S1y!sG$!s>%O6!#7l$i281d!s1$8!s?$2!x=&7!x=$1128121!vg$7!t?'tQ1t!t?$Pg02JR!|J$f2O3O6S1zQ1z!#7+5LQ1P!s\'0!#7>&lQ1q!w3+2!|l+!#9w-k!#9z%!{5$!sU$!u+%!#:R+4!#:R7!{x${Q1p!s\2!#:K$f!#9v+fQ1f!td$QQ1H!#7r$O6Q1Tg01iK!s6'S1|Q1|!#9S8U!sg$!#91&q!uU'1!{4%f0!}7$7f6f4O2S1}!zo$S1~Q1}!zs1Q17!{g36!{g16!~6+Q1Vf6!sp%20f!{G10S21f4O2!#3f+!tb%!te97f5O2S22!ss&3Q22!te:!sY$f7!sO&4f7!sN1f5O2!|g/1Q23Q17Q24!t0%5O3f8!vD$1!s=$0!v-$26!s6$3!t-%25!u'&8!wo$1Q26!wo&1Q26Q26!wo$~g00bUf6!#6x$3O6S27Q27!wd-!u,$!uc%~!s\'!td+2Q22!tZ%!t1$1}O2S28Q28!sg9}Q1}O3e!xj00!{u$2Q1lf0O6i291E!s8$9!s['X!vT$g!yS$3!uk,1rf3O2!uh'L!~h&!#6|F;f:f1f8!#6|K29!#5Q$!#4/&Q21!us$!s=&!#9t'8!y$'!{2%!#9I$7f1!wz%:!#9R&2!#<%$6f1!s8+<!x>+2!#?9'!|c+{Q2<!}&3[!}&,[Q1[!#Cz+!xx&=O1S2>Q1H!s7%O6S2?Q2?!w\6!tw$2>!tW&@!ss$!}6&2<!uD'Z!s/$Zf0Q1\!#E0$6O2S2AO1S2BQ!#@s/Q2AQ!#@o'S2C!{g3d!#AD'6!s{%!v'&2!}U+\!s2%!#Ap/2!sz/D!}Y3E!#>?,!u'&!u-93f7O2S2FO1S2G!u-3F!t2/H!u-=7!s{-!#K-$!ty03!sm/I!sm1!#;u0ZQ2G!t#2!sw$O3S2JO3f:!wN$Z!vR2!v=$O3S2K!sB$3!tY%2J!#:u&!v_+Z!{t33!ss28f0O3S2LQ2L!#<8'!sR'!tG%!v?0!{1$;O2S2Mf0O4S2N!tO-!#<E+!|~'3!sh82f<!#=+%2OQ2O!tF%2!{=$!sT63f=O2g00T1Q1!#Kf$4O2!{p%!|3%!s]62M!wG,O2i2:1o!~F%:!~F'10!wF+NQ2N!#>+&!v4&;!x>2!#>6$2PO3Q1y!sL,!#>6/:!#>1A:!#>1,ZQ2KQ2KO3eQ2Bg02L2!|]%O6S2QQ2Q!#;_5ZQ2B!sY&!yQ,H!yQ12I!ys$!yJ'2C!wc+Q2H!wd/!vQ$2C!#3G%!sP$2C!uz26Q2DO3S2R!ui/6!}</O6S2SQ2S!t|9CQ2R!#86+1!sC%!#86%2;f0O6!#81,!}[&Q2@Q1\Q2=!|`3Q2=Q!#MI9!u&/4Q1_O3!#4k%!{N05!t/'<Q1\!#6t$!xP1!t,;S2TO3!vf'L!#9S3f0!{R'!#9R+<!y0$9!#9R6S2U!#9U6!#9L%6!#:Z42EQ!sY9!#5E'7Q2TQ!~G8!t|5!yE0f0O3!u35=f<f1f:!u39V!u3>7!v:7!sX9!#5Y&!#3rE:O2S2Wf0O4!wJQAf@f1f>!#=vJ!u:&;!so,!y7+2f3!~\%XQ1af?f>f2f<O4S2Y!t%5O3S2Z!|u,!#L`,:Q1af>f=f1f;O4S2[O3S2\!#KZ'!tF7!#5S$!#6%']f0!t?5Q!t=/Y!#6r&!su-0Q2]!uS+2YO3!sj6!ur40Q2XQ!uV9!#7S'!#OT'!t|-4f=O2f1O4S2^!s|&=!ve,4f1O4!sh$@!v9&2]!uw,2^!#4O1LQ2]!#NQ'2]Q2]!#NQ+<Q2X!#72%2f<!wg%O6S2_Q2_!#4<0i2;2z0!s}$;!#8}$!u/+!ul'af0!xC'O3S2`Q2`O3f>Q1ag02<:!wz'!z8-!#QC0<!#<1$aQ2a!#QCA?!x:'bQ!#Q-'2b!u[,bQ2b!u[,?Q1x!u[+?!#Pr0!#9bA1S2c!#9e&ag02>F!u</!sB'!vH1!#;g-112!#Pv,!|j-!uE-2f;!uE%Q2\!yk<:!}P22[!yk9e!|,&Q2Wf;O4g02M[!|='f:O5O6!#4i-:Q!#<y2:!v=02i2<1a!s1$<!vB21!#<~4!#8f$;Q1\Q!#Ho$!#9o0:!#8h:!#:a+i2=1w!t=$=Q1rO1Q1m!#:~1LQ1c!v1&2Q1h!ui$!#;`71?!s`3g02O7S2df4f3Q1Ff1O4!sp&0Q!s<%f2!|h'ei2>1g!tX$>i2?5flush!s5$?!s+$6i2@3gz!s9%@!ya%o").
Qed.
#[local] Hint Rewrite gzsw4_c1_gz : gzsw4loc.
Local Lemma gzsw4_c0_gz : forall z gzh s flush g, gzsw4_c0 z gzh (set_gzhead s g) flush = gzP g (gzsw4_c0 z gzh s flush).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "#$a|p%1p%2p%3p%4p'2g005XS10g0000g001HS11g002hS12Q12Q!sA$5>S13!s1$14DS14Q14g02PPS15g008iS16f3f1O2O1g0183S17g02QmS18f2O2S19O2Q17f2g00P]S1:O2S1;O2S1<Q!st$Q15f3O1Q!sO%!s@$=O3f4g003FS1>Q10Q15f2O1!s0$3!s+$4Q14f0!sZ,Q1=O3i201bpB0120g008OS1?!sS+!si+7Q18f1O2S1@!tg%1Q!tb%AO2S1BO2!t1'BQ1BO3eQ15Q16f2f0O2S1CO1S1Dg02S?!s9%O6S1EQ1En0112000020101!tu/Q1DQ!t:%AO2!sz$Q!uK&=!uG%g00;cS1FQ11Q1!vQ$G!s?$Gf0g00<eS1H!sA%Q16f4!vs%Ig02TfS1JO4S1K!sU%g02C4S1Lg006VS1Mg003dS1NQ1IO1S1Og02CRS1PO2g0068S1QQ1Mf3g02V?S1RO2O1S1SO2S1Tg02FKS1UQ1IQ1JO2!t/%Q1Mg02WRS1Vg00ijS1W!t&$O!va%Q!sV$g02GaS1XO2g02XoS1Y!sJ$Q12g01<^S1ZQ16f5f3O2S1[f4O2!uS$FQ!z:$<CS1\Q1!wp$!u|%!v5%!s:%O2S1]Q!u-$g00?]S1^f0!tL&O1S1_g01;CS1`!s<%!yG%]Q1MQ1VQ1Wf0!tz+S1aQ!vu&!t='Zf0g01>=S1bg00EaS1cO1!vJ$T1S1d!u7$0T!v>$eO4!sd1!wp$=ES1f!tv%4S1gn010!s#$!y,$S1hi211spB2121S1i!tj'L!s%$Mg02DoS1j!tu3kg014aS1lg02ZMS1mf5O1Q1mf1O1O2O2!v+%f5Q!x/'nO2!vS'2!t/$Uf0Q1XO2!u$21Q!uJ$!{=%oO4S1pi221xi232rcn2001122000120121123S1qQ!uM3!s40!t'&!zx$!t<'2!|5$4S1rg02O7S1sf:f9f1f7O4i241rn10112400021012300!tJ64S1t!vX%i259old_flush!s9$5!tR1!s41S1u!s71g00UbS1v!th$!{='!#3#&4!#3#'3!vz%7f3!ys%!v\+2f4Q!}+%w!sd'L!yw$N!sd%PO2Q!|S%xQ1U!sS%!|M,!zF&4!|B/f4!we$S1yQ1Y!sk%2Q1Zf5!|&+!uq&!udGz!s71O3O3!#5g$!#3t&!#6@$!#3g'!uM+Q1[!uN&{!uN2Q1[!uO+!z&$4!z&+|O2S1}!~V$[!u_7!sa$!~|/[!zH&Y!s{&2Q!~m%6f4O2S1~f5!~m-Q!~h2]Q1_Q!|G3kQ1lQ1mf6!{|76!tx&O2Q!zzQrQ1sf;f:f1f8O4!zaJ20!wnK!tH3!zL$3!wZ4f5!wY%21!z%35!wX+|O2S2!y]$5!z%85!z%05!z%%23Q1Y!sk%!z%$6!w>'!u9[O3O3f!yt/{!uK+2!sC%6Q1>!s@$K!s+$!sL&f0O3i261p!zc$6Q1?!sJ%O2!sI'KQ1KO3eQ!}h+wO3S24g00W6S25!#3g$!}I%O6S26Q26!#<y5!so$24!so$!#?&'}Q22!th+2!}x+!#>?'LQ1Mf0!w-,!sU$i271z!t|$7Q!#?E%xO!sY+xQ1x!t3$Og00:D!#=D$O6S27Q27!#>a8T!sY$!#>Q%22Q!}X5UQ1~!xJ$S28!|o4~O1S29!#8}&2:!sU'!|u'~!|u/7f5O2S2;f6!|u[7!|u77!|u`<f;f1f9!|uM<!zb=S2=!|j84!|O36!|O+n!|$%6!w$&>!|O36!#<{+2?!sP&!|R$@Q1Y!sn%!|R$7!vs'!tnAA!#7G;!xj&!xm62;!tk&B!xm32;!tl-C!sR'!xj&2;!xj/8f6O2S2Df7!xj[8!xj78!xj`=f<f1f:!xjME!#4NJ!xg&5!vf-f7!ve&F!xR37!vd-G!sP&!vc%!{W%!xO$8!vX'!tSM!#5m22B!te+2FO3S2HO3f8!#5p&!zh&2>O3S2I!#5}'f0Q2H!y<&6Q2!sR%!#Cg'3!sa,6f0O3S2JQ2J!tE%!sH%!sW%!#Ja,1f9O!#Bs$2!#73+f0f0!t3'S2L!#70%2!#70+2KQ2!#70,9!#:D+1!sr%MO3Q!#77$9!s9%O6!#5~$i281d!s1$8!s?$2!xI&6!xI$1128127!vk$6!t:'IQ2IO3eQ28g02JRS2N!}W$f4O3O6S2OQ2O!#84728!s_&!w9&0Q2CQ2G!w+&g00lZS2P!~5&Q2P!#7'&MQ1V!#Jh'S2Q!sZ$i291c!u-$9!#89%2?!#89'2?Q2?!tq$9g00n2S2R!#@T$O6S2SQ2S!#8<72:!s\$!#8<&G!~M9D!#3h%T!}|$DO1S2U!~#,9f7O2S2Vf8!~#[9!~#79!~#`>f=f1f;!~#MW!|R/S2X!}t86!}_38!#@\/8!vF&YQ1Y!#4L$!}_$9!v8'!t33Z!#6z<!vT%!wS7V!t3&[!wS$VO1S2\!wS,:f8O2f9O2S2]!wSY:!wS7:!wS`?f>f1f<!wSM^!#5#<!wP&7!v2-f9!v1&_Q1Y!yc%!w>$:!u~%`!wA$!sy>!#5l3[!t3+2_O3S2aO3f:!#5l/6Q2YO3S2b!#5l/a!#5l+Y!#5l;8!#5l$cQ2c!#5lA;O2S2d!#4{$eQ!#5Z+e!#5Z+eQ2e!#5Z+;Q!#5K,;!#5K0!#5FPbQ2bO3eQ2TQ2N!{>$f6!#5A$fQ2f!#5A8T!sZ&!vf&2Q2\!wV&!v]+2!|#/3Q12f0!sI+!#FB,!sM'!u^&!s\,!s<%3eQ2Ug02[]!#?'$O6S2gQ2g!te-00!tS+U!s]+!tQ,9!tQ,!yY$!|L';f9O2f:O2S2h!|LY;!|L7;!#QW&2i!|OY@f?f1f=!|OMj!{T/!z7'Q1Y!~<%!|+$;!u^%k!|+$!sV0!#46'7!sQ$!vh%1Q2hQ16Q2k!|d%lO3f<!vp$1!s=$`f8O2S2m!s6$3Q11f0Q2l!so&8!xE$1Q2m!xA&1Q2mQ2m!x9$]g01D[S2nf:f8f9!y}%oQ2o!x>61Q2]!s^$!tH&2l!t>'G!|Y&!wxT<!wx%3O1O2S2p!w{+<!w{+q!w{YAf@f1f>!w{Mr!wK%!wu&:Q1Zf<f;!#91%!sC&!wb+8!u^$!#PJ'QQ1MQ1^Q2dO!#b]'2s!s>+f1!s=-tO3f>!{s'!#c7%2!so/f0!sR&Q2t!}O00Q1_!#?X'1_Q1_!~O$^Q16f0!yf%uO1S2vg00XT!s9%O6S2wQ2w!#P|8!tn$2v!tj+x!sz$!#?v&t!uX']!x&%f0Q1`!#it$<O2S2yO1S2z!v$$!#_b$1S2{!xU1MQ1jQ1WQ!sR%|!#=D'!xj$=!xj%4!xj%}!xj+=!xj+~O2S30!#cG1Q2y!#H^%p!#bv6!#fG12yQ!#e]'!yX1S3!#JC6!s]%f<!u>'!x1'2!x1+Q1`!s4%!un-32!un8f2!#@0+!uW$!uH%3!#ei22!uGMf2!uF,S3!uI4!#Pp236!#@f-!x@%!xC93f=O2S37O1S38!uS/!x@93!#M<+!x=&>!x=%5!x=$39!x=+>!x='3:O2S3;!x=337!x=N37!x=;!x:==!u`-!#sb$!uSBf3!uR,!u?$!u0%<!w}33!w}N3!w}/=!u1?!#AG01Q38Q16!u1&!wj%>O3f@!#8L+!zN%!}J$3?!s:$!#8P%3>!#8P13!#Kx&1Q3?Q3!#Kx$zg01C8!~3%O6S3@Q3@!#8K8z!sY$!tG&3>!t9']!#8K%h!#6@,!ul&>Q1`!#_-$!sF,!#6C:!#]['6f1f?O!|I,S3A!#Ij+1!s=-BO3fBQ1>Q!#O'$0!#O'-2QQ3B!t7&!#No&1a!#6=+aQ1aO3e!t?&0f>!za%CQ2R!s4&6S3DQ3D!#688!t]$3C!{h+a!#65'3B!|p6!#sb1!#6C$@O2S3EQ1bQ!#sb$S3FQ1eO4S3G!{\3E!yT/H!yT1!w6/@!{6'!vM'!#4/,!#u732!tI/I!tI&JQ!#3[2!#3G,!uR&!uUG3fAO2S3K!t2,!t/&L!uR3K!uR/M!uR=A!t><f3!u@/N!t7&OQ!|v3!|h1]Q3L!t-13O!sH$D!x8$]!t536Q3I!wz%P!t0&Q!sL$!sq&!#Y#+!|/'P!|/+!~j20Q!#y&4!t-$NfA!vF&!}o0]Q3Q!zx&]Q3QQ3QO3eQ3FQ2nf2f@!us+3O6!x{13JO3S3RQ25!s;/!xY%O6S3SQ3!#W@6]Q3GQ3R!#Jm,]Q3M!vJ2=!vJ03H!v&-M!v&/!u6%H!u6,HQ3H!#ML&!tc,4O3S3T!tx0!#;1-O6S3UQ3U!t|9HQ3TO3e!sC&1!sC%pB2!zr$Af0O6i2:1!#`7$:i2;2w1!tm$;!#6U%O1Q38f0O6!sH%!s}&2{!#>P032O3!#\</3;Q3<!#72&!#42$2!#\7/!#9L+!#\='!#9G+!sb$!#4N/33!#4N'33Q3!t;$2|Q2R!#7C+VQ3V!#4@73!se$!#43'<!}\6!#<e016f4f>O2S3W!#To$3X!#:h9S3Y!}j3W!}j/Z!}j=>!#4>&!#<N04!#>z2?!#>z$6!#Nw/?!#XE,!u2/y!tv<[!|w24!tu/\!#5,<<!#5,8!vO45f?O2S3]!vO&^!#@BI]!tU/_!vL=?!tI823!#?HH5!t4/`!#5P>GQ3^!#LV%?Q23O3S3a!#<9&!#Xx'>Q1yO3S3!#Y[/3!#Y[+1y!#Y[;@f0O3S3cQ3!#Y[BC!#hI%3d!#YX+3d!{l&GQ3dQ3d!#YX+C!#YX-C!#YX]3bQ3bO3eQ3XQ2Nf4Q1Xf>O3O6S3eQ!#3N'!|o/GQ3X!sZ$!u=&3a!v5']!ws/f0!zZ<f!#=>1!xP/@!s\:!zb+6!xt$!w52!tH0!vA&Af0O!yF=!#7g/f!y''!wd<DO2S3gf0O4!uc,!u>1E!zB22!$2e%1O2S3hO4!u7-!#<B63gQ1oO4S3iQ!#94'!#;\2f2fEO2Q3hO4S3j!#9P-!#:9'jQ3jO3fH!#9c&iO2S3kQ3k!#FE5]Q3iQ3i!#9w1DQ1p!yp&!s8'f1!tj$!#<A%2fD!z;/D!z;00i2<1a!s1$<!z@D3^!#9_33Y!#6203[!#9_/]Q3_!#3,03`!x&$B!#<k&Z!v],3_!#<k4Z!#<k+ZQ3Z!ur2>Q3\O3S3l!uu/>!#6:-O6S3mQ3m!#<k8ZQ3l!#<k;;!uc5!#Sn135!uc$!se82s!se4!#9F$2xQ1`Q2uO!#O3D!sL$!#9d0!#a]%2!#D^$nO2Q!#aQ$!#Ve1u!#VeNu!#QNT:!t~'!#^]6!te-!#^;BO!#>6&]!t+/;!vI'tQ1`!#\p$!#RUB!#Mr+Q2pO2Q!#_b$!#RR01!#RRM1!v2IS3oO3!{$'G!#a{3f0!s3%!#`l-BfAf1f?!#`l6S3!ti74!}|&<!t,4Q36Q!sY9!#4k,3oQ!#6m+!sa'!t|8!wI/=!#73$!u33CfBf1f@!u39q!u3>=!v:7!sX9!#8&,!sS'!#LB7!tW$2S3r!#84$!wJOGfFf1fD!#e8J!#:?&!so,1!#9e'f3!#>D$sQ1sfEfDf2fBO4S3t!t%5O3S3u!#9K/!#?\'Q1sfDfCf1fAO4S3vO3S3w!#:X&G!tF7!#Q_$B!#?k&xf0!t?5Q!t=/\!#<j&!su-0Q3x!uS+3tO3!sj6!ur40Q3sQ!uV9!x#%!$7a-!t|-4fCO2f1O4S3y!s|&C!ve,4f1!#<b$fF!#@6&x!uw,3y!#8i1GQ3x!#BJ+xQ3x!#BJ+BQ3s!#;5'B!wg%O6S3zQ3z!#8V0i2=2z0!s}$=!#LU$!u/+!ul'sf0!xC'O3S3{Q3{!#PJ$sg02<:!wz'Q1!#E#9B!#E#$|Q3|!#@AAE!x:'}!#E#,}!u[,}Q3}!u[,E!#=j-E!#E#PS3~!#E&&sg02>F!u</!sB'!vH3>1o!xa%>!xa$1127!#E7'!|o/!uJ-2fA!uJ%Q3w!yp<@!}U23v!yp9e!|2&Q3rfAO4g02]@!|B'f@O5!#V?2!#7v1!v>$!#A]/@!#A?0!#A:71!vS+>!vP'!#:8$sQ1`!#pB%!#=[Cd!#::DQ2d!#=HNd!#:<H!#?h+i2?2w!uY%?Q2kO1Q2h!sD/@1w!sC$@!#|D&1Q2\!#@O1GQ2X!wz&6Q2Z!#A1=C!s`5=!s`&4Q2A!s`=1}!s`41u!s`&2Q1z!s`><!s`3g02^\S40f4f3Q1Cf1O!#7n&0Q!s<%f2!#3z&ei2A1g!ux$Ai2B5!$SZ%012B!s+$1i2C3gz!s9%C!|s%o").
Qed.
Lemma gzsw_deflate_core_gz : forall (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  deflate_core_gz z gzh (set_gzhead s g) flush = gzP g (deflate_core_gz z gzh s flush).
Proof.
  intros z gzh s flush g.
  change (gzsw4_c0 z gzh (set_gzhead s g) flush = gzP g (gzsw4_c0 z gzh s flush)). apply gzsw4_c0_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_core_gz : gzsw.
(** B: the model's deflate_core_g through the copy, unconditionally (the walk pairs the two bodies; A at the
    header step) *)
(*              B by the stages (deflate_core_g's head gzsw4_g0 .. g2 against gzsw4_c0 .. c2 at z = (g =? 0); the
   header step pairs through gzsw_gzhdr_gz, A, as the whole-body walk did) *)
Local Lemma gzsw4_g2_gz : forall gzh s flush g,
  gzsw4_g2 gzh (set_gzhead s g) flush = gzP g (gzsw4_c2 (g =? 0) gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_g2 gzsw4_c2]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_g2_gz : gzsw4loc.
Local Lemma gzsw4_g1_gz : forall gzh s flush g,
  gzsw4_g1 gzh (set_gzhead s g) flush = gzP g (gzsw4_c1 (g =? 0) gzh s flush).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "##jIp%1p%2p'2g0000g001HS10g002hS11Q11g003FS12g00lZS13g00ijS14f2O1Q!s5$5>S15g005XS16g02C4S17g006VS18g003dS19g008iS1:f3f1O2S1;O1g02CRS1<O2S1=g0068S1>Q18g02DoS1?f0O1g00P]S1@O2O1O2Q17Q18Q19f3O1Q1<O2Q!sX$Q1?Q14f3O1O1Q!sS%S1AO2S1BO3i201cpB0120Q12Q11Q19!u3%1Q15Q16!s|%f0!sw&AO2Q!s^%11z!s^$1g008OS1C!sS+!si+!tQ32!tQ-O2S1DO2!t3'DQ1DO3eQ19Q1:f2f0O2S1EO1S1Fg00:DS1G!s<%O6Q14Q!sA%Hg00n2!s>,!t~,Q1F!tM3H!tI-!t;$!uf$6Q1B!s+$5g00;cS1IQ10Q1!tm$J!s?$Jf0g02FKS1KQ1:f4f2O2S1Lg02GaS1MO2S1N!sO$0!ut+Q1LO1S1Og02I7S1PO2!x#$1fWS1Q!sC&R!t[%2S1Sg00Q;S1TQ1Lg019hS1UO2Q1Ln010!s#$20000S1V!t2$IQ!z@$<CS1WQ1!vo$!tw%!u0%!s:%O2S1X!wQ&0O1Q1PO2S1Yg029@S1Z!yS&<eS1[!s\-f0g00=ES1\!sk%4!tP3]!sP%!v3$Q!sa&1!wF$4S1^g02`5S1_f8f1f6O3i221ri232rcn10112200021012300i241xi251sn2001124000120125122pB2125S1`!tP01g00UbS1a!tD$!wd%!z1,4!z174!z10Q1Kf4Q!w{%b!w{2!sf%!wr%Q1Q!s5%!wi&cQ1Tf4Q1UO2f!v34d!w]+Q!wX/!vJ1^g02A[S1eQ18f5!t#$!vE&4!v:5!v0?f!v01O3O3i261b!}B$!{4+!{s%!{#+Q!zz%5f3O2S1g!ux$!zr4g!y>+h!uy%!s9&!uz&iQ1TQ1g!u{$Q1g!u|3j!u|HQ1_f9f1f7O3!umO!uj1Q!xo%3!uT-f5!xD&k!xD35!xD15!uH&S1lO2S1mQ1Tf5!xG%5!uI3n!uIJ!xB$6!xB%!uS%4!uS]O3O3f!#72$JQ!{P+bO3S1o!s9$5!tG&!uz'k!xq%71p!xq$7Q1b!sN$!#4w%!xw'!sU$4f0O3S1pQ1p!t4%!sH%!t:%!~,&Q1:!u:$!~4&q!tC-f0O3!t3%S1rQ1C!sA$q!#7k%JQ1qQ1qO3e!t;&7!#3$+1!sr%sO3g00W6S1t!sG$!s>%O6!#9>$i281d!s1$8!s?$2!vQ&7!vQ$1128121!vQ$7!t?'oQ1o!t?$Ng02JR!~:$f2O3O!{f+N!sH'!#:z$!~5&!#:z-h!#:}%!y'$uO2Q1m!u\&1!#;X+!s\4!sY$!|;$vQ1l!s\2!#;Q$c!#:|+cQ1c!tT$OQ1G!#99$O6Q1Rg01iK!s6,!sS%S!sS$!#:<&m!~''0!{@%f0!}>$:f6f4O2S1w!z{$S1xQ1w!{#1Q1:!{s36!{s16!~=+Q1Tf6!sp&yf6!{p3zf4O2!uV&!tb+!te97f5O2S1{!#3-%{!tb:!sV$f7!tA&|f7!sN1f5O2!{n+!s\%y!uf%}!s6$5!si&:Q1|!sR%!yO%!wB$0Q1}!wB&0Q1}Q1}!wB$xg00bUf6!#7o$!y:'0Q1x!sH'!sb%w!sb,wQ1wO3en01126!tj$100!zA$6Q1if0O6i291E!s8$9!s['V!te$d!xC$3!u7-nf3O2!u4'J!}4&!#6/F:f1f8!#6/P!~N'Q1z!t5JeQ18f7!#4s$!t?%!#4sOO3!wI,!#Dx,0!|F0v!zE&1!#9`'~!|C3Y!|C,YQ1Y!#DA+0!xm$20O1S21Q1G!s7%!|D,8Q2!s{&22!s_$!|O'~!zh'X!s/$Xf0Q1Z!#E;$6O2S23O1S24Q!#A?/Q23Q!#A;'S!#7I1!#6z$!#Ah%!{n%!#BI&2!|n+Z!s2%!#B</2!sz/!|r327!va+!u'+!u-93f7O2S28!t-3Q28!t//9!u'=7!sx-!#JK$!tv0!ur-!sj1!#::,X!u{2!uf$O3S2:!sB$5!t,&!tB0!t:$!u\+7!vC+X!z^35!t-28f0O3S2;Q2;!#:U'!sR'!tZ%!u~01:f1f;O2S2<f0O4S2=!tb-!#:b+!{h'5!sh82f<!#;I%2>Q2>!tF%!ze%!sT63f=O2g00T1Q11f0O2O4O2!{@%!{j%!s]62<!w-,O2i2:1o!}$%:!}$'10!#33$XQ2=Q2=!#<I&!v4&;!w}2!#<S$2?O3Q1t!sL,!#<S/:!#<NA:!#<N,XQ2:Q2:O3eQ24g02L2!|A%!}&&XQ24!sE&!wK%25!w,+Q29!w-/!us$25!~9&!sP$25!uD26Q26O3S2@!u3/6!|B/!tF,5Q2@!#7=+1020101!#7=&!#FK$:f1f5O2S2A!#3r&2Bf0O6!#7Q,!|f&Q22Q1ZQ20!|^50!{o;!u//4Q1]O3!#3v%!zu05!~z'~Q1Z!#5K$!ww1!t,;S2CO3!vk'J!#7d3f!s3&!#8r-;f1f9!#8rJ!#8l%6!#8f4!{|,!#8f/8!#8f$!t3%!#8fI!~G-2!{d%!~C4!uQ5!#38/f0O3!u`5<f1f:!u`R7!vbF!u_$9!u_%!t2%!u_N!#4CI:O2S2Df0O4!xLQ@f1f>!ujR;!sm,!z7+1f3!#3'$E!uf&;!uf%>f2f<O4S2F!t15O3S2G!~&,!#K^,:!sk&:!sk%=f1f;O4S2HO3S2I!#JV'!tV7!#62$!#6`'Jf0!tG5Q!tE/W!#7Q&!su-0Q2!tY';Q2F!v>7!v&50Q2EQ!u^9!#82'!uZ$2J!u8-!u,-4f=O2f1O4!#581JQ2J!#Ly'2!s4$!#Ly'<Q2E!#7=%1f<!wK%!#Le&f0O1Q2H!xy-!#Nr0<!#;C$KQ2K!#NrA?!vm'LQ!#N]'2L!tb,LQ2L!tb,?Q1s!tb+?!#NI0!#8tA!#ND%!#:L-11210!wh6!tp/2f;!tp%Q2I!wq<:!{d22H!wq9eQ1_f=Q2Df;O3g02aN!z?%f:!#8x$!#3N+:Q!#;Z2:!ud06i2;1a!s1$;!ui21!#;_4!#9%$BQ1ZQ!#9R$!#9%0A!#7z:!#9s+i2<1w!t=$<Q1nO1Q1j!#:81JQ1`!v,&2Q1f!ue$!#;387Q1=!#^--Q1;!#^//!t#3g02bjf3Q1Ef1O3!t2&0g02O7Q1uf3f!{@$!t?$i2=1g!tu$=i2>5flush!s5$>!s+$5i2?3gz!s9%?o").
Qed.
#[local] Hint Rewrite gzsw4_g1_gz : gzsw4loc.
Local Lemma gzsw4_g0_gz : forall gzh s flush g,
  gzsw4_g0 gzh (set_gzhead s g) flush = gzP g (gzsw4_c0 (g =? 0) gzh s flush).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw4 ()) [] "#$`Xp%1p%2p%3p'2g0000g001HS10g002hS11Q11g003FS12g005XS13g02PPS14f2O1Q13g005>S15!s1$14DS16Q16f0g0183S17g02QmS18f2O2S19O2Q17f2g00P]S1:O2S1;O2Q!s[$Q14f3O1Q!sL%;O2S1<O3i201bpB0120g008OS1=Q13!sX,!tU$7Q18f1O2S1>!t0%1Q!t'%?O2S1@O2Q!tp$Q1@Q1@O3eQ14g008iS1Af2f0O2S1BO1S1Cg02S?!s9%O6!s['!t9%CQ!t'%?O2!sk$Q12!sD$<!s+$5g00;cS1DQ10Q1!tY$E!s?$Ef0g00<eS1F!sA%Q1Af4!v,%Gg02TfS1HO4S1I!sU%g02C4S1Jg006VS1Kg003dS1LQ1GO1S1Mg02CRS1NO2g0068S1OQ1Kf3g02V?S1PO2O1S1QO2S1Rg02FKS1SQ1GQ1HO!t}%EQ1Kg02WRS1Tg00ijS1U!t&$O!vR%Q!sV$g02GaS1VO2g02XoS1W!sJ$!x~$1<^S1XQ1Af5f3O2S1Yf4O2!uS$DQ!yR$<CS1ZQ1!sy$!u|%!v5%!s:%O2S1[Q!u-$g00?]S1\f0!tL&O1S1]g01;CS1^!s<%0!sg$[Q1KQ1TQ1Uf0!tz+S1_Q!vu&!t='X!z9$>=S1`g00EaS1aO1!vJ$T1S1b!{7%TSO2S1cO4!sd1!wp$=ES1d!tv%4S1en010!s#$20000S1fi211spB2121S1g!tj'J!s%$Kg02DoS1h!tu3ig014aS1jg02ZMS1kf5O1Q1kf!v,$O2!v+%f5Q!x/'lO2!vS'1!t/$Sf0Q1VO2!u$21Q!uJ$!{%%mO4S1ni221xi232rcn2001122000120121123S1oQ!uM3!s401S1p!t-%!z{$!t?'1!{|$4S1qg02bjS1rf9f1f7O3i241rn10112400021012300!tK64!vV%i259old_flush!s9$5!tP1!t^3s!s71g00UbS1t!tc$!{;'!~n'4!~n+3!vx%7f3!yq%!vZ+1f4Q!}&%u!sd'J!yu$L!sd%NO2Q!|Q%vQ1S!sS%!|K,!zD&4!|@/f4!wc$S1wQ1W!sk%!zJ$5!|$0Q!{{/!w&1qg02O7S1xQ1Kf6!s}$!v}&4!vxO!vkGy!s71O3O3!#6]$!#4y&3Q15Q!#4l+!vT+Q1Y!vU&z!vU2Q1Y!vV+!{/$4!{/+{O2S1|Q1S!sd&!vf3!sa$!#4%-Y!{M&W!s{&1Q!#3r$6f4O2S1}f5!vp;!}@%]Q!}L3iQ1jQ1kf6!}%76!tx&O2Q!|#F~!w{1Q1rf:f1f8O3!wlq!s41Q!{Q%3!wX4f5!wW$!{'35!wS+{O2S20Q1S!sP%!{'45!{'05!{'%21Q1W!sk%!{'$6!w9=!v-4!z~$7!z~%!v8%4!v8~!z{$f0Q12!t\$I!s+$!zz%zf0O3i261p!{C$6Q1=!sJ%O2!sI'IQ1IO3eQ!#3O'uO3S22g00W6S23!#5I$!#30$!#>J%!s[$22!s[$2!un$L!~K+!#>i$JQ1Kf0!wD,Q2!tU$71z!tU$7Q!#@L%vO!#?y'vQ1v!sx$Mg00:D!#>Z$!#?c+R!sE$!#?S%20!}U6SQ1}!xL$S24!|l4}O1S25!xS&S26!sU'!|r'}!|r/7f5O2S27f6!|r[7!|r77!|rO28!|r5;f1f9!|reS29!|g8!|O46!|O+l!|$%6!v~&:!|O36!#={+2;!sP&!|R$<Q1W!sn%!|R$!vq=!uf5!|R$8!|R%!up%!|RdS2=!#8D;!yj&!ym627!#7X727!uk->!sO'!yg&27!yg/8f6O2S2?f7!yg[8!yg78!ygP@!yg5<f1f:!#7[r!yd&5!va-f!v`%S2A!yO3!vb/B!sP&!va%f!v`+f8!vV<!uK5!yL$9!yL%!uU%!#6xq!#6j0!|G&2:O3S2CQ!#6w&f0!u|+2A!y{+6Q2:!sI$!#FP'5!sk,6f0O3S2DQ2D!t/%!sH%!t5%!#MJ,1f9O!#EY$2E!t>-f0!t3'S2F!#84%2E!#6]%EQ2!s4$!#84'9!#<&+1!sr%GO3Q!#8;$9!s9%O6!#7Q$i281d!s1$8!s?$2!v[&6!v[$1128127!vU$!#8k&2CQ2CO3eQ24g02JRS2Hf6Q1Hf4O3!#98'24!sK&12g00lZS2I!#3O%Q2I!#8C&KQ1T!#M&'S2JQ2BO3i291c!t_$9!#9=%2;!#9='2;Q2;!tJ$5g00n2S2K!#Ai$!#9@'26!sH$!#9@&B!~Q9?!#4n%L!~'$?O1S2M!~-,9f7O2S2Nf8!~-[9!~-79!~-PO!~-5=f1f;!~-WS2P!}{86!}f38!#A`/8!vD&QQ1W!#4Q$!}f$9!v6<!u'5!}f$:!}f%!u5%!}fVS2R!#7~<!xP%!xS7N!#7U+NO1S2S!xP,:f8O2f9O2S2T!xPY:!xP7:!xPPU!xP5>f1f<!#7Xd!xM&7!v,-f9!x;&VQ1W!z^%!x;$:!u|%W!x>9U!x>8;!x>%!t{%!#6~c!#6p56Q2QO3S2XQ!#6p37Q2V!#6p-QQ!#6p:8!#6p$YQ2Y!#6pA;O2S2Z!#6#$[Q!#6^+[!#6^+[Q2[!#6^+;Q!#6O,;!#6O0!#6JPXQ2XO3eQ2LQ2H!}#$f6!#6E-L!sF&!#HW%!}=,5Q11f0!x:&!v,&!#HF$!sM'!u3&!s\,!s<%3eQ2Mg02[]!#@F$!t:&1Q2M!sI+!t=,9!t=,!wJ$!|O';f9O2f:O2S2\!|OY;!|O7;!#SX&2]!|RI^!|R5?f1f=!|RW!yN'Q1W!~=%!|/$;!u\%_!|/9^!|/8<!|/%!tX%!|/V!{G+7!zq'0Q1AQ2Wf8O2S2`!s6$5Q10f!s>%_!}{%a!s\&8!xv$0Q2`!xr&0Q2`Q2`!xj$Tg01D[S2bf:f8f9!z'+0Q2T!sJ$!t>&2a!t4'E!|K&!xQT<!xQ%3O1O2S2c!xT+<!xT+d!xTIe!xT5@f1f>!xTQ!xN&:Q1Xf<f;!#:b:e!xA8=!xA%!tE%!xAP!x;+8!t8$!|h%!#g2%!#SX'O!#SX%!z&$fO1!s8%Q1\f!#=#&O1S2g!~G03Q1]O!#Sg']Q1]O3eQ1\Q1Af0!zt%hO1S2ig00XT!s9%!#Sx+!t-$2i!t&+j!sf$!#An&g!#<A&[!xI%f0Q1^Q1Af2f<O2S2kO1S2l!uG$f!u]%S2m!xt1KQ1hQ1UQ!sR%n!u=&!y1&=!y1%4!y1%o!y1+=!y1+pO2S2q!#8%,[Q1SQ2k!#=k%n!w763!#jE12kQ!#i['!yw1S2r!#;x5!s]%f<!u>'!wI'2!wI+Q1^!s4%!un/s!un8f2!#B&+!uW$!uH%t!uH2f2!uGMf2!uF,S2u!uI3v!|E3w!#A^-!x@%!xC93f=O2S2xO1S2y!uS/!x@:x!#DU,!x=$>!x=%5!x=%z!x=+>!x=+{O2S2|!x=4x!x=Ox!x=;!x:==!u`-!#vu$!uSBf3!w}-zO2Q!u0%}!w}33!w}N3!w}/~!u1?!#AB,0Q1A!z,&!}%$3!#7'$!#8D+!uG%!x$$31!#8H130!#8H'3!s4$3eQ2lg01C8!}x%!#8C+l!sE$!tA&31!t3'[!#8C%f!#6:,!uE&>Q1^!#aG$!sF,!#5;3!#OV$0!#OV-2J!#K/+1!#Uo+32!sa&!#OV&1_!#5++_Q1_O3eQ1U!#5+$>!yd$33Q2K!s4&!#5#'!t%$33!zW+_!#4|'32!{_6!#vO1!#52$@O2S34Q1`Q!#vO$S35Q1cO4S36!sX234!xC-37!xC1!vL/@!y}'!uq'!~v-!#w|32!tI/8!tI&9Q!~J3!~6-!uR&!uUG3fAO2S3:!t2,!t/&;!uR3:!uR/<!uR=A!t><f3!u@/=!t7$Q!{b3!{T-[!sh3AQ38!wU%>!tt&?!sL$!u\$3;!#X^+!zx'>!zx+!}420Q!#{J4!t-$=fA!uy&!|L0[Q3?!z?&[Q3?Q3?O3eQ35Q2bf2f@!uN+3O6!xV139O3S3@Q23!s;/!x4%!ze&[Q36Q3@!#IH&[Q37!uL-<!uL/!tX%7!tX,7Q37!#KI&!t,+2uO3S3A!tB0!#8u-!tF,7Q3AO3en011200102010!#EE$0!#c{+1Af1f?O!za,f0O6i2:1E!sP$:i2;2w1!tq$;!#4/%O1Q2yf0O6!sH%!t=&2m!#<@02sO3!ul&!~x%2!#[P/!#7%+!#[V'!#6|+Q2}!#3$12t!#3$'2tQ2tO3eQ2nQ2K!#53/3Q2q!sC$!#@c&}!|66!#:-01Af4f>O2S3B!#S5$3C!#819S3D!|D3B!|D/E!|D=>Q!#9o74!#<C2?!#<C$6!#M8/?!#Va,!u2/w!tv<F!{v2!#4g/G!#3_;!vL&!vOE5f?O2S3H!vO&I!#=cH3H!tU/J!vL=?!tI821!#<iH5!#>q:!#Vt5>Q1wO3S3K!#Vt4?Q21O3S3L!}V,w!#Vw;@f0O3S3MQ3M!#VwAC!#fi%3N!#Vt+3N!{B&EQ3NQ3N!#Vt+C!#Vt-C!#Vt]3KQ3KO3eQ3CQ2Hf4Q1Vf>!#Vt,3C!sF$!u%&3L!v-'[!wI/f0!z0<O!#;F1!w~/<!s\:!#Zr-1!vy4!tH0!v,&Af0O3!xt<!#:C-3O!x\'!wP<DO2S3Pf0O4!uc,!u>1E!yp22!$3Z%1O2S3QO4!u7-!#:o63PQ1mO4S3RQ!#8?'!#:12f2fEO2Q3QO4!#8X4R!#8X+RQ3R!#8X1DQ1n!y2&!s8'f1!t@$!#:D%1fD!yU/D!yU00i2<1a!s1$<!yZD3I!#8<33D!#5603F!#8<'1[Q3E!ui,3J!uP5E!uP,EQ3E!uP2>Q3GO3S3S!uS/>!#4t-!#;&+EQ3S!#;&:2|!#:C4r!#:C1v!u,$!#;i8!#Os%Q2ZO!#T?'3T!sz4!#8%$2jQ1^Q2hO!#K7D!sL$!#8G0!#^Y%2!#As$UO2Q!#^M$!#MR1h!#MRNh!#MRT:!t~'!#[$6!te-!#Z^BO3!#3R%[!t+/;!vI'gQ1^!#X4$!#NYB!#JS+Q2cO2Q!#\,$!#NV01!#NVM1!v2IS3VO3!{%'E!#[x3f!s3&!#]4-!#A}$!#]4I!}V&<!t$4Q2w!t%3x!#S\%:O2!t3&!#\zI!#4M,3VQ!#6O+!t;'!uQ8!wv/=!#6m$!u`3Bf1f@!u`R=!vbFx!#@{%:O2!t2&!u_N!#89%!t,'!#J~7!sz$2S3W!#8C$!xLOFf1fD!ujRA!sm,1!#9r'f3!#>=$X!uf&A!uf%Df2fBO4S3Y!t15O3S3Z!#9`/!#?]'!sk&@!sk%Cf1fAO4S3[O3S3\!#:u&E!tV7!#P+$B!#?t&]f0!tG5Q!tE/Z!#=/&!su-0Q3]!uc+3Y!v>7!v&50Q3XQ!u^9!x5%!#=E&3]!u8-!u,-4fCO2f1!#;x3EQ3]!#B#+]Q3]!#B#+BQ3X!#;P'B!wK%!#B#&f0O1Q3[Q1!#Cc9B!#Cc$^Q3^!#?9AE!vm'_!#Cc,_!tb,_Q3_!tb,E!#=4-E!#CcVi2=1o!vg%=!vg$11270!wm6!tu/2fA!tu%Q3\!wv<!$0T23[!wv9eQ1rfCQ3WfAO3g02dC!zD%f@!#?m'!#3S%@!#702!ue$!#@N/@!#@00!#@'71!uz+=!#F_&3Q1[Q3TQ1^!#=@%!#<mCZ!#9LDQ2Z!#<ZNZ!#9NH!#>z+i2>2w!uY%>Q2_O1Q2\!sD/?1w!sC$?!#x>&1Q2S!#?a1EQ2P!wv&6Q2R!#@X<2>!s`59!s`&4Q2=!#A:=!#Ay2EQ1s!s`&2Q1y!s`>!$Q-%!#3o$1!#ji$!$]W&!s{3g02e_f3Q1Bf1O!#IA$1f0g02^\Q2ff3f!~N$!t;$i2@1g!v9$@i2A5!$S1%012A!s+$1i2B3gz!s9%Bo").
Qed.
Lemma gzsw_core_gz : forall (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  deflate_core_g gzh (set_gzhead s g) flush = gzP g (deflate_core_gz (g =? 0) gzh s flush).
Proof.
  intros gzh s flush g.
  change (gzsw4_g0 gzh (set_gzhead s g) flush = gzP g (gzsw4_c0 (g =? 0) gzh s flush)). apply gzsw4_g0_gz.
Qed.
(** C = GZH_BLIND (                           (A)): deflate_core_g commutes with set_gzhead when the two
    gzheads agree on zero *)
Lemma gzsw_deflate_core_g : forall (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_core_g gzh (set_gzhead s g) flush = gzP g (deflate_core_g gzh s flush).
Proof. intros gzh s flush g Hz; rewrite gzsw_core_gz; rewrite <- (gzsw_gz_same s) at 2; rewrite gzsw_core_gz, <- (gzsw_zero_eqb g (ds_gzhead s) Hz); reflexivity. Qed.
(** the driver's deflate() (deflate_gm: the call's stream fields first), the same premise *)
Lemma gzsw_deflate_gm : forall (gzh : gz_header) (s : deflate_state) (zc : ZCall) (flush : Z) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_gm gzh (set_gzhead s g) zc flush = gzP g (deflate_gm gzh s zc flush).
Proof. intros gzh s zc flush g Hz; cbv beta iota zeta delta [deflate_gm]; rewrite gzsw_set_strm; rewrite (gzsw_deflate_core_g gzh (set_strm s (cstrm_of_call zc)) flush g Hz); destruct (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) flush); reflexivity. Qed.
(** GZH_BLIND (                           (A)), in the ruling's words *)
Theorem gzh_blind_core : forall (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_core_g gzh (set_gzhead s g) flush
  = (set_gzhead (fst (deflate_core_g gzh s flush)) g, snd (deflate_core_g gzh s flush)).
Proof. intros gzh s flush g Hz; exact (gzsw_deflate_core_g gzh s flush g Hz). Qed.
Theorem gzh_blind_gm : forall (gzh : gz_header) (s : deflate_state) (zc : ZCall) (flush : Z) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_gm gzh (set_gzhead s g) zc flush
  = (set_gzhead (fst (deflate_gm gzh s zc flush)) g, snd (deflate_gm gzh s zc flush)).
Proof. intros gzh s zc flush g Hz; exact (gzsw_deflate_gm gzh s zc flush g Hz). Qed.
