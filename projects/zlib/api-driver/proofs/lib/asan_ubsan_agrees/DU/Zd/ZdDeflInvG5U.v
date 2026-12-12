(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 5: the HCRC state, the
   header's end. It writes BUSY_STATE and flushes: a short flush returns (bytes still pending, the held bits still
   cleared under hn), a full one goes on to the blocks with the real bits (ZdDeflInvG2U.G_unzb). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U ZdDeflInvG4U.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflInvG5U () := KReplay.lz_vm "##Z9I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z!sD/4Init5Logic2eq00C!tl[2DU2Zd;ZdDeflInvGU2sgC!ubx9ds_gzhead!t-y:set!vf$us!t/l6ZIface3arr!szl4Prog3blk!x=29Datatypes6option00!z3y5cstrm00K!ye;1K!{S~!{S+1C!tN76eq_in!y9m9!tP&Lz=flush_pending!tK88!tK%_r!|^b<!|^,2U7fp_keep!}t83and!}u^!}#D!{vr!t-07ds_wrap!~,zds_gzindex!t/y;ds_sym_next!t0yCds!z,'_buf_size!t8y=ds_last_!{J$C56Stdlib6ZArith6BinInt1Z3eqb!#3|;4bool00!sc=ltb!u4y<cs_avail_out!zj}strmK!#<O>2!sD=8positive!sKI3!vGzset_bi_vali!#<4~bi_buf!},zset!#7''!t0x?!t0-!u>p!#>L%7arr_set!s~s5wrap8!}6<4land!z;G1!}y=add!sC<6shiftr!uLs6wrap16!}/@!u$>leb!sC=sub!t}x32!#:r|!{a~!{a2!#6K{8!#H8$rm!t,y>!#;},!u:|>cset!#9l~!t3,tota!#:y~cs_emi!#4=s9arr_slice!xU~!xU&!#7Lu!~#$64!u2y<cs!xE~!xE$;ds!#>%~!#J>%!#>$~:set!#UHb!#WF4@sg_!#O0/".
Local Open Scope Z_scope.

Lemma fp_set_status : forall s v, flush_pending (set_status s v) = set_status (flush_pending s) v.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflInvG5U ()) [] "#$K8p%1p%2p%3p'2g0000S10g001VS11Q!s1$24S12!s1&NS13f1g003\S14f0O1f0O3g005<S15f0f1O2O3f1Q11g006]S16Q11!s%C6!s+'!sSG!s%;6!s%4!sA2!s2+!sn?g0081S17g009CS18Q17O1Q!s-:g009eS19!s^%;CS1:Q10Q15g00;]S1;frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OsS1<p+027O2O2i207ds_slidpB0120i21!s7$trm!s7$1i22Bds_pending_buf_blk!sB$2i23;ds_head!s;+3i24;ds_prev!s;+4i25=ds_window!s=+5i26;ds_sel!s|,6i27=ds_high_water!s=$7i28;ds_bi_va!t}'8i299!s;%buf!s9$9i2:9ds_insert!s9$:i2;:ds_matches!s:$;i2<=!u_$atic_len!s=$<i2=:ds_opt!s:+=i2>:ds_sym_en!tG%>i2?;!s:&nex!t6%?i2@>ds_lit_bufsize!s>$@i2A8ds_depth!s8$Ai2B!vX&p_max!s;$Bi2C!s;+!tK'Ci2D7!s;&!s7$Di2E!u~$l_coun!tH%Ei2F>!s;%max_cod!tH%Fi2G=ds_d!s=1Gi2H=ds_!sT2Hi2I=!sl%tree_dl!s=$Ii2J!s=/fc!s=$Ji2K?ds_dyn_d!sV/Ki2L!s?1!sX&Li2M!s?'l!sX/Mi2N!s?1!sX&Ni2O=ds_nice!x,%!s=$Oi2P=ds_good!s=-Pi2Q!w[$trategy!s;$Qi2R8ds_leve!t<%Ri2SA!x}$x_lazy!sh-Si2TC!sA&chain_leng!w{&Ti2U>!{@'!s>-Ui2V<ds_lookahea!y8%Vi2W>!z3'_sta!zK&Wi2X!ts&!s;,Xi2YB!sS+availabl!w\%Yi2Z=!tE'!ty,Zi2[?!sY+!t]-[i2\!xz%ock!tG-\i2]!|f$ash_shif!s=%]i2^<!s='mas!};%^i2_!s<+bit!|C%_i2`!s<+!{E+`i2a8!}$%_!tQ%ai2b!zs&!v'%bi2c7!u:&!s7$ci2d>!~o,!sr+di2e9!s>+!s9$ei2f!s9$!tl,fi2g!s9%!ti+gi2h!s9%!sr+hi2i!{L$ast_flus!tk%ii2j9ds_metho!tm%ji2k:ds_gzinde!}D%ki2l9!s:$!u<+li2m7ds_wr!}B&mi2n:!#5s+!s:$ni2o>!#6/,ou!w-%oi2pC!#6G1!ty+pi2q>!sC1!s>$qi2r9!#4T%u!u_%r!#9=~!#9=Ni2s1dn0112s0001s112r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120Q12Q10Q13f0Q14f1O1f1O3Q15!uo$2O3g00=CS1=!sL&1Q14f2O1f2O3S1>!s<$!#AZ%=_S1?f0O1Q15Q1?f3!sL$2S1@O3!x=$sg00?@!so2Q1?f2O!tB$!sq&f0Q!sY1^f2O1g00A2S1A!sJ$!s4$MS1B!sd'1Q1B!sm'!sI,BmS1C!sI-C!sI5DKS1D!sI-D!sI5ElS1E!sI-E!sI5GNS1F!sI-F!sI'!sF&I8S1G!sF-G!sF%O2!s$'!us'1Q14Q!vd%O!v@$0O1O3f3!#CHF!sJ-!#E$~!#E$KQ17Q!#DvAQ!#Dq&J\S1Hg00K9S1I!s9%KYS1Jg00L6S1Kg00MYS1LQ1I!vI$Hf8g00O7S1Mg00OUS1NQ!s%'g00P:S1OO1O1O1S1P!s,%QO2g00P_S1Rg00RBS1Sg00ScS1Tg00UES1UQ1TQ1UQ1<g00VkS1VQ11fqfng00XCS1Wg00YYS1Xf9Q!tF$Z7S1YQ!s%6!tJ&!s$,S1ZO2O1O4S1[!tV$Z\S1\fnQ1M!sT%2S1]O2Q!tA$Q1[Q1]Q!t>$[9S1^g00[YS1_f9O1!sX$PO1S1`!sx%O2Q1\!sV$!sq'!t/$]0S1aO2Q!s'%I!}Y%]NS1bQ1`f8O2Q1RQ1S!ui+Q!ud+Q1Wf9!t$'!tc$^f9Q!t=$!t#$kS1cf8!s7&Q1<n010!s#$20101!s41S1d!uu%eg00^HS1fg00__S1gQ!s@'hO2Q1eQ1h!s`1!u/,I!|$-I!~~&!xt':Q1QO2S1i!uD1!s+%;ftfs!#99~!#99HOsS1j!v}&sfpQ1WQ1Xf;Q!y%,k!x2$fp!x|/l!x|,kQ1l!s\$^Q1_f;O1Q!xj2l!xj/Q!xe2Q!x`%:O2S1m!vE1!td1f;!sy'!tJ$^f;!xR+cf:!s2+j!x^An!wc+Q1cQ1gQ1nO1S1o!s=$1Q1JQ1KQ1L!s=&pO1S1qQ1fQ1oO1S1rO2Q1qQ1r!s}3sO2S1t!uM$g00a@S1uQ!}o$bfS1vQ1uQ1nQ1\g00dES1w!t,&xQ1s!zu&ejS1yg00gOS1zg00i4S1{Q1pg00jRS1|!#3{$klS1}!sc$Q!sc%4!sc$mQS1~!t,%nhS20Q1pO1!t&%1!v>$!u'$s!#7r&tO2S2!{$&21!vN?O1fnO3f!{2$9!{2%2!{\=!{I7u!{K~!{KLOsS23!yc&tfq!{I&<!{I,2!zi%fq!{I-25!{I+24Q25!{I,<!{I425!{I9S26!{L0;O2S27!vH0!tg2f<!s|&!tM%^f<!{L-!{X+23!z?228!x#4o!x#%:Q11fnO2Q1m!x#H;fv!w{~!w{LOsS29!v8&ufrQ1Wf=!w6+fr!wn/:!vG%=!vG-!vS'S2;Q29!v94p!v9-oO2S2<Q2<i2t1bn0112t01020000pB212t!s:01!s:%!#3F,!xM$22!{e9!#8-~!#8-If1OsS2=!vj&rfo!{e&:!{e->!vu%o!vu/?!{e,>Q2?!{e,:!{e5?!#80E9O!vB1!ta2f:!{_'!tG$^!#7y,c!#=v'Q2=!#8,?2@O1S2A!#7s22@O1O1S2BQ1fQ2AO1S2CO2Q2BQ2C!y322!#=o@u!u3$!#7w$!#={&;Q1QO2Q26Q!}<3S2DQ1\Q1wQ2DO1S2E!tg4!s=$FO1S2GQ1fQ1g!s9&HO1S2IO2Q2GQ2I!s|3J!v6%yQ1zQ1{Q2FQ1|!s~$}!se$Q2EQ2J!wc%~!wf$0Q2FO1Q!s_$!#8`%2G!s5%!w$%Q2H!s5&S2K!#8h%K!#3Y:i!v=4!v53!#8\7!~-2Q1Xf=!zB-LO2Q!~&%!z3%LQ2:!z3,=!z35:!z3F<O2Q!~b6!vo3M!wm'MO1S2N!wm4!s=$OO1S2P!wm'!s9$QO1S2RO2Q2PQ2R!s|3S!wm2O!wm-MO1Q2NQ2S!wm2OO1Q!s_$!wm'P!s5%!wm'Q!s5&S2T!ud$!#4|+!t{+6!#N[$!tu%!s3$O2S2U!w{@!#4j6w!#8X~!#8XJOsS2V!yN&vfs!yN&>!yN-W!x}$fs!#4j-X!y],WQ2X!y],>!y]5X!#=Q:Y!y''YO1S2Z!y'%f0!w,'!s<$[O1S2\!w3'!s9$]O!yu4^!xw2[!xw-YO1Q2ZQ2^!xw2[O1Q!s_$!xw'\!s5%!xw']!s5&S2_!xw'q!#:u,pO2S2`Q2`!#:p6Q27!}yS!wK2f>!#7T&!w1$^f>!#7T,!#<x'2V!v$3a!vr'aO1S2b!|w4!s=$cO1S2d!vs'!s9$eO1S2fO2Q2dQ2f!s|3g!v~2c!v~-aO1Q2bQ2g!v~2cO1Q!s_$!v~'d!s5%!v~'e!s5&S2h!v~2!t{+;!|w/;!|w'i!|wL;fx!|s~!|sLOsS2!#N%&wftQ1Wf?!#BI+t!|,1^f?!xX-!xd'S2k!xG'kO1S2l!|;3!s<$mO1S2n!vO'!s9$o!|;5p!x;2m!x;-kO1Q2lQ2p!x;2mO1Q!s_$!x;'n!s5%!x;'o!s5&S2q!x;'r!|;-qO2S2rQ2r!|;8!x_,9!x_/9!x_'s!x_?2j!v7'jO1S2t!v73!s<$uO1S2v!t#'!s9$w!v75x!v72u!v7-jO1Q2tQ2x!v72uO1Q!s_$!v7'v!s5%!v7'w!s5&S2y!v71!v,<!s:-1!#G4&!s:7!#>e52T!#:L'!#:,42_!|p+!#4fN2h!s],!t?5q!uFEQ!x-52y!u}m!vMM!#EB/Q1H!y@%!#W8,!s>&g010KS2zQ1<O1S2{!#ET$!#=X5!#^r%Q1}!sQ&|Q1g!s1&}!#<7$g011mS2~!s<%30!#<E'O2S31!zx$gQ31!#`e%!~c&S3!#[A'}Q32O1!sK$!s-$!#<U%Q30!#<V/S33!sr'3!sr1!#C=8Q2{O!#a78Q2|Q!u3%30!t&'4!t&'4!tv35Q1^Q2~Q35!t]'2S36!{_$zQ36!s;+!#a\B37O1S38O1S39!}\&37O1O1S3:O2Q39Q3:!sY3;!uL%37!x?-g!~v,37!~v&!t&%<Q3;!~=138!~=,37O1Q!sJ%!uh$=!~@,3=O1!sb%1O2S3>Q1cQ1KQ3>!s='!uj$?!#Qc%3?!s=+S3@O!#cL&uQ3@!t}&@!v#?O!z_%!yB$AO3e!#m&-!s=$O1Q!s?$pB0120!s+$1!s+$2!s+$!#pC$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!$&H$!#{$$!vb%!#yr$!#zm$!#{z%!s+$j!s+$!#|q$!$&%$!$2B$!$-$$o!s+$!#{_$q!s+$!#zI~!#zIO!#zD~!#zD~!#zDD!{n&f3!#>c$4!s/$3Q1=!sA,4!sA%1!sV$0g013MS3B!#z-%5O1f!~<$Cf0O2Q3CO3i2u1z!x-$u!se&Q10!#z#'Q!sa$f0f5O2S3D!#w5&2Q3D!#@j$!#w:~!#w:~!#w:EQ!$=$&Q!$;H$;O2O!#3j$!#3|~!#3|~!#3|~!#3|~!#3|~!#3|~!#3|~!#3|~!#3|+pB212sQ14f4O1f0O6i2v1H!s<$v!#3$%13f2!#49%!#4I&3Q1@O3ei2w2_!sS%wQ1?Q1>O1g014n!$/i/O6Q15f2f1O2f0O6!t&%i2x1!$8I$xi2y1!$4z$yo").
Qed.

Section G5.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).
  Local Notation HI := (HI ws hs PBL ILEN OCAP tot0).

  (** one header byte, with room *)
  Lemma put_HI : forall s c, HI s -> ds_pending_out s = 0 -> ds_pending s < ds_pending_buf_size s ->
    HI (put_byte s c) /\ ds_pending_out (put_byte s c) = 0 /\ ds_status (put_byte s c) = ds_status s
    /\ ds_pending (put_byte s c) = ds_pending s + 1 /\ ds_pending_buf_size (put_byte s c) = ds_pending_buf_size s.
  Proof.
    intros s c Hs P0 R. pose proof (HI_pbs ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Pb & _).
    pose proof Hs as (H & D & SN & B & W & HB).
    split; [| destruct s; cbn in *; repeat split; assumption || lia].
    split; [destruct s; exact H|].
    split; [apply G_put_byte; [exact HPBL | exact H | exact D | exact SN | lia]|].
    destruct s; cbn in *. repeat split; try assumption; lia.
  Qed.

  (** the adler reset after the header CRC bytes *)
  Lemma adl_HI : forall s, HI s -> HI (set_strm s (cset_adler (ds_strm s) crc32_init))
    /\ ds_pending_out (set_strm s (cset_adler (ds_strm s) crc32_init)) = ds_pending_out s
    /\ ds_status (set_strm s (cset_adler (ds_strm s) crc32_init)) = ds_status s
    /\ ds_pending (set_strm s (cset_adler (ds_strm s) crc32_init)) = ds_pending s.
  Proof.
    intros s (H & D & SN & B & W & HB). split; [| destruct s; repeat split].
    split; [destruct s; exact H|]. split; [apply G_adler; [exact D | exact W | unfold crc32_init; lia]|].
    destruct s; cbn in *. repeat split; try assumption; lia.
  Qed.

  (** what the HCRC state returns *)
  Definition HRH (r : deflate_state * option Z) : Prop :=
    let '(t, o) := r in
    dc (hn t) /\ ds_sym_next t = 0 /\ ds_bi_valid t < 8 /\ 0 <= ds_bi_valid t /\ 0 <= ds_bi_buf t < 2 ^ 16 /\ ds_wrap t = 2
    /\ match o with
       | Some rc => rc = Z_OK /\ cs_avail_out (ds_strm t) = 0 /\ (hdr4 (ds_status t) = true \/ ds_status t = BUSY_STATE)
       | None => ds_status t = BUSY_STATE /\ ds_pending t = 0 /\ ds_pending_out t = 0
       end.

  (** HI facts as HRH's head *)
  Lemma HI_HRH : forall t, HI t -> dc (hn t) /\ ds_sym_next t = 0 /\ ds_bi_valid t < 8 /\ 0 <= ds_bi_valid t
    /\ 0 <= ds_bi_buf t < 2 ^ 16 /\ ds_wrap t = 2.
  Proof.
    intros t (H & D & SN & B & W & HB). split; [exact D|]. split; [exact SN|]. split; [exact B|].
    split; [exact (proj1 HB)|]. split; [exact (proj2 HB) | exact W].
  Qed.

  (** the header's end: BUSY_STATE and the flush *)
  Lemma busy_end : forall s2, HI s2 ->
    HRH (let x := flush_pending (set_status s2 BUSY_STATE) in if negb (ds_pending x =? 0) then need_room x else (x, None)).
  Proof.
    intros s2 H2. cbv zeta. rewrite fp_set_status.
    destruct (flush_HI ws hs PBL ILEN OCAP tot0 HPBL s2 H2) as (Hf & Af & Pf & Sf & Zf). cbv zeta in Hf, Af, Pf, Sf, Zf.
    set (x2 := flush_pending s2) in *.
    pose proof Hf as (Hh & D & SN & B & W & (B0 & BB)).
    clearbody x2.
    change (ds_pending (set_status x2 BUSY_STATE)) with (ds_pending x2).
    destruct (Z.eqb_spec (ds_pending x2) 0) as [P0 | P0]; cbn [negb]; unfold need_room; cbv iota beta.
    - (* drained: the real bits are back *)
      cbn [HRH]. pose proof (Pf P0) as Po.
      assert (Ez : hn (set_status x2 BUSY_STATE) = sg BUSY_STATE 0 x2).
      { unfold hn, hz, ZdDeflInvGU.hs, zb, sg. destruct x2; cbn in *. rewrite P0. reflexivity. }
      rewrite Ez. rewrite (hn_hdr x2 Hh) in D.
      assert (U : dc (sg BUSY_STATE 0 x2)).
      { apply (G_unzb ws hs PBL ILEN OCAP tot0 HPBL); [exact D | ..]; unfold sg; destruct x2; cbn in *;
          first [assumption | lia | (unfold BUSY_STATE, INIT_STATE, GZIP_STATE; lia)]. }
      split; [exact U|]. destruct x2; cbn in *.
      split; [assumption|]. split; [assumption|]. split; [lia|]. split; [assumption|]. split; [assumption|].
      split; [reflexivity|]. split; assumption.
    - (* bytes still pending: need_room in BUSY_STATE; the bits stay cleared under hn *)
      cbn [HRH].
      assert (A0 : cs_avail_out (ds_strm x2) = 0)
        by (destruct (Z.eq_dec (cs_avail_out (ds_strm x2)) 0) as [E|E]; [exact E | exfalso; exact (P0 (proj1 (Af E)))]).
      assert (Ez : hn (set_last_flush (set_status x2 BUSY_STATE) (-1)) = hn (set_last_flush x2 (-1))).
      { assert (Hl : hdr4 (ds_status (set_last_flush x2 (-1))) = true) by (destruct x2; exact Hh).
        rewrite (hn_hdr _ Hl). unfold hn, hz, ZdDeflInvGU.hs.
        replace (ds_pending (set_last_flush (set_status x2 BUSY_STATE) (-1))) with (ds_pending x2) by (destruct x2; reflexivity).
        replace (ds_bi_valid (set_last_flush (set_status x2 BUSY_STATE) (-1))) with (ds_bi_valid x2) by (destruct x2; reflexivity).
        replace (ds_status (set_last_flush (set_status x2 BUSY_STATE) (-1))) with BUSY_STATE by (destruct x2; reflexivity).
        replace (hdr4 BUSY_STATE || negb (ds_pending x2 =? 0) && (ds_bi_valid x2 <? 8)
                 && negb ((BUSY_STATE =? INIT_STATE) || (BUSY_STATE =? GZIP_STATE))) with true.
        - unfold zb, sg. destruct x2; reflexivity.
        - destruct (Z.eqb_spec (ds_pending x2) 0) as [E|_]; [contradiction|]. destruct (Z.ltb_spec (ds_bi_valid x2) 8); [reflexivity | lia]. }
      rewrite Ez. destruct (HI_HRH _ (lf_HI ws hs PBL ILEN OCAP tot0 x2 Hf)) as (D' & _).
      split; [exact D'|]. destruct x2; cbn in *.
      split; [assumption|]. split; [assumption|]. split; [lia|]. split; [assumption|]. split; [assumption|].
      split; [reflexivity|]. split; [exact A0 | right; reflexivity].
  Qed.

  (** the two header-CRC bytes and the adler reset, from pending_out 0 with room for two *)
  Lemma crc2_HI : forall s, HI s -> ds_pending_out s = 0 -> ds_pending s + 2 <= ds_pending_buf_size s ->
    let a := cs_adler (ds_strm s) in
    let s3 := put_byte (put_byte s (Z.land a 255)) (Z.land (Z.shiftr a 8) 255) in
    let t := set_strm s3 (cset_adler (ds_strm s3) crc32_init) in
    HI t /\ ds_pending_out t = 0 /\ ds_status t = ds_status s.
  Proof.
    intros s Hs P0 R. cbv zeta.
    destruct (put_HI s (Z.land (cs_adler (ds_strm s)) 255) Hs P0 ltac:(lia)) as (H1 & P1 & S1 & Q1 & Z1).
    destruct (put_HI _ (Z.land (Z.shiftr (cs_adler (ds_strm s)) 8) 255) H1 P1 ltac:(rewrite Q1, Z1; lia))
      as (H2 & P2 & S2 & Q2 & Z2).
    destruct (adl_HI _ H2) as (H3 & P3 & S3 & _).
    split; [exact H3|]. split; [congruence | congruence].
  Qed.

  Lemma hcrc_state_HRH : forall gzh s, HI s -> ds_status s = HCRC_STATE -> ds_pending_out s = 0 ->
    HRH (deflate_hcrc_state gzh s).
  Proof.
    intros gzh s Hs St P0. unfold deflate_hcrc_state. rewrite St, Z.eqb_refl. cbn [negb].
    pose proof (HI_pbs ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Pb & Pp & Po & Pop).
    destruct (negb (gzh_hcrc gzh =? 0)).
    - destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + 2)) as [LT | GE].
      + destruct (flush_HI ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Hf & Af & Pf & Sf & Zf). cbv zeta in Hf, Af, Pf, Sf, Zf.
        destruct (Z.eqb_spec (ds_pending (flush_pending s)) 0) as [F0 | F0]; cbn [negb]; unfold need_room; cbv iota beta zeta.
        * destruct (crc2_HI (flush_pending s) Hf (Pf F0) ltac:(rewrite F0, Zf; lia)) as (H3 & _ & _).
          cbv zeta in H3. apply busy_end. exact H3.
        * cbn [HRH]. destruct (HI_HRH _ (lf_HI ws hs PBL ILEN OCAP tot0 _ Hf)) as (D1 & SN1 & B1 & B01 & BB1 & W1).
          assert (A0 : cs_avail_out (ds_strm (flush_pending s)) = 0)
            by (destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending s))) 0) as [E|E];
                [exact E | exfalso; exact (F0 (proj1 (Af E)))]).
          split; [exact D1|]. split; [exact SN1|]. split; [exact B1|]. split; [exact B01|]. split; [exact BB1|].
          split; [exact W1|]. split; [reflexivity|].
          split; [destruct (flush_pending s); exact A0 | left; destruct Hf as (Hh & _); destruct (flush_pending s); exact Hh].
      + cbv iota beta zeta.
        destruct (crc2_HI s Hs P0 GE) as (H3 & _ & _). cbv zeta in H3. apply busy_end. exact H3.
    - cbv iota beta zeta. apply busy_end. exact Hs.
  Qed.
End G5.
