(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 10: the whole front
   (ZdDeqEarlyU.front_spec_g: f1's checks, f2, the header pass, blocks_or_idle) keeps ZdDeflInvG7U's DIGc. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG8U
  ZdDeflInvG9U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflInvG10U () := KReplay.lz_vm "##MMI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tlx9ds_gzhead!t-l9!t-&Lz=flush_pending!t/l6ZIface3arr!szl4Prog3blk!we29Datatypes6option00!y=y5cstrm00C56Stdlib6ZArith6BinInt1Z3eqb!tk<4bool!sc?ltb!yWy<cs_avail_out!t1y7ds_strmK!|-?2!sD=8positive!sKI3!vGzset_bi_valid!t1y:!t1&buf!t/y;set!~,t!t00?!t0-_bufK!#7:~!#7:&1!#4Ir7arr_set!s~s5wrap8!~D<4land!{IG1!#3/<add!sC<6shiftr!uLs6wrap16!~=@!u$>leb!sC=sub!t}x32!}yzds!|o~!|o3!#7Y{8set_strm!t,y>!vD,!u:}>cset!#:z~!t3,tota!#</~cs_emi!#4=s9arr_slice!xU~!xU&!#:rn!~#/64!u2y<cs!xE,K!#Ij:1!tKy;ds!#?Q~!#JV%!#?P$".
Local Open Scope Z_scope.

Lemma fp_gzhead : forall s, ds_gzhead (flush_pending s) = ds_gzhead s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflInvG10U ()) [] "#$+Np%1p%2p%3p'2g0000S10Q10g001VS11g0020S12g002NS13g003nS14f0O1O1Q13!s/$3f0Q!sJ$5OS15Q12!s%C5!s+'!sSG!s%;5!s%4!sA2!s2+!sn?g006cS16g0085S17Q16O1Q!s-:g008W!s[%:5S18g00:RS19!s9%;2S1:g00;OS1;g00=2S1<Q19Q10Q18f8g00>PS1=g00>nS1>Q!s%'g00?SS1?O1O1O1S1@!s,%AO2g00@8S1Bg00A[S1Cg00C<S1Dg00D^S1EQ1DQ1Eg00FDS1Ffrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OsS1Gg00GjS1HQ12fqfng00IBS1Ig00JXS1Jf9Q!u~$K6S1KQ!s%6!v&&!s$,S1LO2O1O4S1M!v6$K[S1NfnQ1=!sT%2S1OO2Q!tA$Q1MQ1OQ!t>$L8S1Pg00LXS1Qf9O1!sX$@O1S1R!sx%O2Q1N!sV$!sq'!t/$MoS1SO2Q!s'%9!{|%NMS1TQ1Rf8O2Q1BQ1C!wI%Q1GQ!ud+Q1If9!t$'!tc$Pf9Q!t=$2g00NjS1Uf8!s7&Q1Gn010!s#$20101!s41S1V!uu%Wg00OGS1Xg00P^S1YQ!s@'ZO2Q1WQ1Z!s`1!u/,9Q11!v4$3!u>%f0!zT,:Q1AO2S1[!uD1!s+%Fftfs!yl~!ylJOsS1\!v}&sfpQ1IQ1Jf;Q!y%,]!x2$fp!x|/^!x|,]Q1^!s\$PQ1Qf;O1Q!xj2^!xj/Q!xe2Q!x`%:O2S1_!vE1!td1f;!sy'!tJ$Pf;!xR+Uf:!s2+\!x^A`!wc+Q1UQ1YQ1`O1S1a!s=$2Q1:Q1;Q1<!s=&bO1S1cQ1XQ1aO1S1dO2Q1cQ1d!s}3eO2S1f!uM$g00R?S1gQ1Dg00SeS1hQ1gQ1`Q1Ng00UDS1i!t,&jQ1e!zu&ViS1kg00XNS1lg00Z3S1mQ1bg00[QS1n!#5[$\kS1o!sc$Q!sc%4!sc$^PS1p!t,%_gS1qQ1bO1!t&%1!v>$!u'$!t9$O2Q1fO2S1r!wJ&r!vN?O1fn!#9w$8f9!{2&s!{\<!{I7u!{K~!{KLOsS1t!yc&tfq!{I&<!{I-u!{I%q!{I/v!{I,uQ1v!{I,<!{I5v!{I9S1w!{L0;O2S1x!vH1!tg1f<!s|'!tM$Pf<!{L-!{X,t!z?3y!x#4oO3f0g00aJS1zQ12fnO2Q1_!x+HFfv!x$~!x$LOsS1{!v=&ufrQ1If=!w;+fr!ws/|!vL%=!vL-!vX'S1}Q1{!v>4p!{?%!v9$oO2S1~Q1~i201bn0112001020000pB2120!s:01!s:%!#3K,!xR%s!{j9!#83~!#83If1OsS20!vj&rfo!{j&:!{j,21!vu%o!vu-22!{j+21Q22!{j,:!{j422!#85E9O!#=o0!ta2f:!sv&!tG%P!#7~,U!#={'Q!wT$!#4b;S23O1S24!#7x223O1O1S25Q1XQ24O1S26O2Q25Q26!y322!#=t@g!u3$!#7|$!#>$&;Q1AO2Q1wQ!}A3S27Q1NQ1iQ27O1S28!tg4!s=$9O1S2:Q1XQ1Y!s9&;O1S2<O2Q2:Q2<!s|3=!v6%kQ1lQ1mQ29Q1n!s~$o!se$Q28Q2=!wc%p!tO$qQ29O1Q!s_$!#8e%2:!s5%!w$%Q2;!s5&S2>!uy%2>!#3^8Q1[!v=4!v53!#8a8!~-1Q1Jf=!zB-?O2Q!~&%!z3%?Q1|!z3,=!#6w4|!z3F<O2Q!~b6!vo3@!wm'@O1S2A!wm4!s=$BO1S2C!wm'!s9$DO1S2EO2Q2CQ2E!s|3F!wm2B!wm-@O1Q2AQ2F!wm2BO1Q!s_$!wm'C!s5%!wm'D!s5&S2G!ud$!#4|+!#@M'w!#PQ$!tu$!s3%O2S2H!w{@!#4j6w!#8X~!#8XJOsS2I!yN&vfs!yN&>!yN-J!x}$fs!#4j-K!y],JQ2K!y],>!#4j4K!#=V92L!y''LO1S2M!y'%f0!y&'!s<$NO1S2O!y&'!s9$PO!yu4Q!xw2N!xw-LO1Q2MQ2Q!xw2NO1Q!s_$!xw'O!s5%!xw'P!s5&S2R!xw'q!#:u,pO2S2SQ2S!#:p6Q1x!}yS!wK2f>!#7T&!w1$Pf>!#7T,!#<x'2I!v$3T!vr'TO1S2U!|w4!s=$VO1S2W!vs'!s9$XO1S2YO2Q2WQ2Y!s|3Z!v~2V!v~-TO1Q2UQ2Z!v~2VO1Q!s_$!v~'W!s5%!v~'X!s5&S2[!v~2!|w+}!|w/}!|w'\!|wLFfx!|s~!|sLOsS2]!xL&wftQ1If?!#BI+t!|,1Pf?!xX-!xd'S2^!xG'^O1S2_!|;3!s<$`O1S2a!xF'!s9$b!|;5c!x;2`!x;-^O1Q2_Q2c!x;2`O1Q!s_$!x;'a!s5%!x;'b!s5&S2d!x;'r!|;-qO2S2eQ2e!|;9!x_+{!x_/{!x_'f!x_?2]!v7']O1S2g!v73!s<$hO1S2i!v7'!s9$j!v75k!v72h!v7-]O1Q2gQ2k!v72hO1Q!s_$!v7'i!s5%!v7'j!s5&S2l!v71!v,<!s:-1!#G4&!s:7!#>e52G!#:L'!#:,42R!|p+!#4fN2[!s],!}042d!uFEQ!x-52l!u}m!vMM!#EB/Q1!#DZ3!s>'g00adS2mQ1GO1S2n!#ET%!#=X4!#^w%Q1o!sQ&o!zv$!s1$!#[2%g00cFS2q!s<&r!#<E'O2S2s!y[$YQ2s!#`j%!~c&S2t!t$,2tO1!sK$!s-$!#<U%Q2r!#<V/S2u!sr'u!sr1!#C=8Q2nO!#a<8Q2oQ!u3%2r!t&'v!t&'v!tv3wQ1PQ2qQ2w!t]'2S2x!{_$mQ2x!s;+!#aaB2yO1S2zO1S2{!}\'y!#Jq$|O2Q2{Q2|!sY3}!#Gl%y!x?-Y!~v-y!~v'!t&$~Q2}!~=2z!~=-yO1Q!sJ%4O2S30!~@,30O1!sb%1O2S31Q1UQ1;Q31!s='2O2S32!#Qc%32!s=+S33O!#cQ&gQ33!s1%33!v#?O1!z_$GO1S34O3e!zs-4!s=$O1Q!s?$i217ds_slidpB0121i22!s7$trm!s7$2i23Bds_pending_buf_blk!sB$3i24;ds_head!s;+4i25;ds_prev!s;+5i26=ds_window!s=+6i27;ds_sel!s|,7i28=ds_high_water!s=$8i29;ds_bi_va!t}'9i2:9!s;%buf!s9$:i2;9ds_insert!s9$;i2<:ds_matches!s:$<i2==!u_$atic_len!s=$=i2>:ds_opt!s:+>i2?:ds_sym_en!tG%?i2@;!s:&nex!t6%@i2A>ds_lit_bufsize!s>$Ai2B8ds_depth!s8$Bi2C!vX&p_max!s;$Ci2D!s;+!tK'Di2E7!s;&!s7$Ei2F!u~$l_coun!tH%Fi2G>!s;%max_cod!tH%Gi2H=ds_d!s=1Hi2I=ds_!sT2Ii2J=!sl%tree_dl!s=$Ji2K!s=/fc!s=$Ki2L?ds_dyn_d!sV/Li2M!s?1!sX&Mi2N!s?'l!sX/Ni2O!s?1!sX&Oi2P=ds_nice!x,%!s=$Pi2Q=ds_good!s=-Qi2R!w[$trategy!s;$Ri2S8ds_leve!t<%Si2TA!x}$x_lazy!sh-Ti2UC!sA&chain_leng!w{&Ui2V>!{@'!s>-Vi2W<ds_lookahea!y8%Wi2X>!z3'_sta!zK&Xi2Y!ts&!s;,Yi2ZB!sS+availabl!w\%Zi2[=!tE'!ty,[i2\?!sY+!t]-\i2]!xz%ock!tG-]i2^!|f$ash_shif!s=%^i2_<!s='mas!};%_i2`!s<+bit!|C%`i2a!s<+!{E+ai2b8!}$%_!tQ%bi2c!zs&!v'%ci2d7!u:&!s7$di2e>!~o,!sr+ei2f9!s>+!s9$fi2g!s9$!tl,gi2h!s9%!ti+hi2i!s9%!sr+ii2j!{L$ast_flus!tk%ji2k9ds_metho!tm%ki2l:ds_gzinde!}D%li2m9!s:$!u<+mi2n7ds_wr!}B&ni2o:!#5s+!s:$oi2p>!#6/,ou!w-%pi2qC!#6G1!ty+qi2r>!sC1!s>$ri2s9!#4T%u!u_%s!#{&~!#{&Ni2t1dn0112t0001s112s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121i2u1!w3%uo").
Qed.

(** f2 keeps the status, wrap and the record pointer *)
Lemma f2_keep : forall s f, let k a := ds_status a = ds_status s /\ ds_wrap a = ds_wrap s /\ ds_gzhead a = ds_gzhead s in
  match f2_spec s f with F2Ret a _ => k a | F2Hdr a => k a | F2Fin a => k a end.
Proof.
  intros s f. cbv zeta. unfold f2_spec, err_return. cbv zeta.
  pose proof (fp_keep (set_last_flush s f)) as (Ks & Kw & _). pose proof (fp_gzhead (set_last_flush s f)) as Kg.
  destruct (negb (ds_pending (set_last_flush s f) =? 0)).
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush s f))) =? 0); cbv iota beta.
    + destruct (flush_pending (set_last_flush s f)); destruct s; cbn in *; repeat split; assumption.
    + destruct ((ds_status (flush_pending (set_last_flush s f)) =? FINISH_STATE)
                && negb (cs_avail_in (ds_strm (flush_pending (set_last_flush s f))) =? 0)); [|destruct (_ =? FINISH_STATE)];
        destruct (flush_pending (set_last_flush s f)); destruct s; cbn in *; repeat split; assumption.
  - destruct (_ && _ && _); cbv iota beta; [destruct s; repeat split|].
    destruct ((ds_status (set_last_flush s f) =? FINISH_STATE) && negb (cs_avail_in (ds_strm (set_last_flush s f)) =? 0));
      [|destruct (_ =? FINISH_STATE)]; destruct s; repeat split.
Qed.

Section G10.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).
  Local Notation F2G := (F2G ws hs PBL ILEN OCAP tot0).
  Local Notation F3G := (F3G ws hs PBL ILEN OCAP tot0).

  Definition FRG (f : Z) (o : front_out) : Prop :=
    match o with
    | FrontRet a rc => DIGc a /\ (rc = Z_OK \/ rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR)
    | FrontBlocks a => DIGc a /\ ds_status a = BUSY_STATE /\ ds_pending a = 0 /\ ds_pending_out a = 0 /\ 0 <= f <= 5
                       /\ blocks_cond a f = true
    | FrontIdle a => DIGc a /\ ds_status a = FINISH_STATE /\ ds_pending a = 0 /\ ds_pending_out a = 0 /\ 0 <= f <= 5
    end.

  (** the lookahead at FINISH_STATE is 0 *)
  Lemma DIGc_finlook : forall a, DIGc a -> ds_status a = FINISH_STATE -> ds_lookahead a = 0.
  Proof.
    intros a (D & _) F. assert (S2 : ds_status (hn a) = FINISH_STATE) by (rewrite hn_status, F; reflexivity).
    destruct (di_finlook _ _ _ _ (co_inv _ _ _ _ _ _ _ D) S2) as (L & _).
    replace (ds_lookahead (hn a)) with (ds_lookahead a) in L by (unfold hn, ZdDeflInvGU.hs; destruct (hz a); unfold zb, sg; destruct a; reflexivity).
    exact L.
  Qed.

  Lemma DIGc_front : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    FRG f (ZdDeqEarlyU.front_spec_g gzh s f).
  Proof.
    intros gzh s f BY Hs G W. unfold ZdDeqEarlyU.front_spec_g, f1_spec.
    pose proof (DIGc_check ws hs PBL ILEN OCAP tot0 s Hs) as CK. rewrite CK. cbn [orb].
    destruct (Z.ltb_spec Z_BLOCK f) as [F5 | F5]; cbn [orb]; [cbn [FRG]; split; [exact Hs | right; right; reflexivity]|].
    destruct (Z.ltb_spec f 0) as [F0 | F0]; cbn [orb]; [cbn [FRG]; split; [exact Hs | right; right; reflexivity]|].
    destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH)) eqn:FF.
    { cbn [FRG]. split; [apply DIGc_err; exact Hs | right; right; reflexivity]. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s)) 0) as [A0 | A0].
    { cbn [FRG]. split; [apply DIGc_err; exact Hs | right; left; reflexivity]. }
    unfold Z_BLOCK in F5.
    pose proof (DIGc_f2 ws hs PBL ILEN OCAP tot0 HPBL s f Hs ltac:(lia) A0) as R2.
    pose proof (f2_keep s f) as K2. cbv zeta in K2.
    destruct (f2_spec s f) as [a rc | a | a].
    - destruct R2 as (Ha & Rc & _). cbn [FRG]. split; [exact Ha | tauto].
    - (* the header pass *)
      destruct R2 as (Ha & Pa & Poa & Na). destruct K2 as (Ks & Kw & Kg).
      pose proof (DIGc_f3g ws hs PBL ILEN OCAP tot0 HPBL gzh a BY Ha Pa Poa Na ltac:(rewrite Kg; exact G)
                    ltac:(rewrite Kw; apply W; rewrite <- Ks; exact Na)) as R3.
      destruct (ZdDeqEarlyU.f3g_spec gzh a) as [t [rc|]]; destruct R3 as (Ht & R).
      + destruct R as (-> & _). cbn [FRG]. split; [exact Ht | left; reflexivity].
      + destruct R as (St & Pt & Pot). unfold blocks_or_idle.
        destruct (blocks_cond t f) eqn:BC.
        * cbn [FRG]. split; [exact Ht|]. repeat split; try assumption; lia.
        * destruct (Z.eqb_spec f Z_NO_FLUSH) as [FN | FN].
          -- cbn [FRG]. split; [exact Ht | left; reflexivity].
          -- exfalso. unfold blocks_cond in BC. rewrite St in BC.
             apply orb_false_iff in BC as [_ BC]. apply andb_false_iff in BC as [BC | BC].
             ++ apply negb_false_iff, Z.eqb_eq in BC. exact (FN BC).
             ++ discriminate BC.
    - (* FINISH_STATE, drained, no input *)
      destruct R2 as (Ha & Pa & Poa & Fa & Ia). unfold blocks_or_idle.
      replace (blocks_cond a f) with false.
      + destruct (f =? Z_NO_FLUSH); cbn [FRG]; [split; [exact Ha | left; reflexivity]|].
        split; [exact Ha|]. repeat split; assumption || lia.
      + unfold blocks_cond. rewrite Ia, (DIGc_finlook a Ha Fa), Fa. cbn. destruct (f =? Z_NO_FLUSH); reflexivity.
  Qed.
End G10.
