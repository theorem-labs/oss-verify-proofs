(*         (Part D, FG (C),           ): SAFEG6x's header case, part 5: when the front's flush leaves bytes pending
   (no room left: avail_out 0), the header pass returns (Some) and never goes on to the blocks. Every header step only
   adds pending bytes, and a flush with no room keeps them, so each flush check of EXTRA / NAME / COMMENT / HCRC
   returns, and HCRC's final one always runs (hdr_some). Defl6x_G.dsafe6x asks bsafe_f for every Y with
   HX = (Y, None), with no "the front went on" guard; this covers the states where the front would have returned. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflSafeG5U () := KReplay.lz_vm "##MWI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tlxCds_pending_buf_size!t8l9!t8&Lz=flush!t8'!t/l6ZIface3arr!szl4Prog3blk!wo29Datatypes6option00!yGy5cstrm00C56Stdlib6ZArith6BinInt1Z3eqb!tk<4bool!sc?ltb!yay<cs_avail_out!t1y7ds_strmK!|8?2!sD=8positive!sKI3!vGzset_bi_valid!t1y:!t1&buf!t/y;set!~,t!t00?!t0-_bufK!#7D~!#7D&1!#4Ir7arr_set!s~s5wrap8!~D<4land!{IG1!#3/<add!sC<6shiftr!uLs6wrap16!~=@!u$>leb!sC=sub!t}x32!}yz!#=0+!|o~!|o'!#7Y{8set_strm!t,y>!#@N,!u:|>cset!#:z~!t3,tota!#</~cs_emi!#4=s9arr_slice!xU~!xU&!#:rn!~#/64!u2y<cs!xE,K!#It:1!tKy;ds!#?Q~ate9!t0%buf".
Local Open Scope Z_scope.

(** no room for output, bytes pending, fewer than 8 bits held, the pending count inside the buffer *)
Definition NR (s : deflate_state) : Prop :=
  cs_avail_out (ds_strm s) = 0 /\ 0 < ds_pending s <= ds_pending_buf_size s /\ ds_pending_buf_size s < 2 ^ 31
  /\ 0 <= ds_bi_valid s < 8.

Lemma fp_pbs : forall s, ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflSafeG5U ()) [] "#$+Np%1p%2p%3p'2g0000S10Q10g001VS11g0020S12g002NS13g0048S14f0O1O1Q13!s/$3f0Q!sJ$5YS15Q12!s%C5!s+'!sSG!s%;5!s%4!sA2!s2+!sn?g006mS16g008?S17Q16O1Q!s-:g008a!s[%:?S18g00:\S19!s9%;<S1:g00;YS1;g00=<S1<Q19Q10Q18f8g00>ZS1=g00?8S1>Q!s%'g00?]S1?O1O1O1S1@!s,%AO2g00@BS1Bg00AeS1Cg00CFS1Dg00DhS1EQ1DQ1Eg00FNS1Ffrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OsS1Gg00H4S1HQ12fqfng00ILS1Ig00JbS1Jf9Q!u~$K@S1KQ!s%6!v&&!s$,S1LO2O1O4S1M!v6$KeS1NfnQ1=!sT%2S1OO2Q!tA$Q1MQ1OQ!t>$LBS1Pg00LbS1Qf9O1!sX$@O1S1R!sx%O2Q1N!sV$!sq'!t/$N9S1SO2Q!s'%9!{|%NWS1TQ1Rf8O2Q1BQ1C!wI%Q1GQ!ud+Q1If9!t$'!tc$Pf9Q!t=$2g00O4S1Uf8!s7&Q1Gn010!s#$20101!s41S1V!uu%Wg00OQS1Xg00PhS1YQ!s@'ZO2Q1WQ1Z!s`1!u/,9Q11!v4$3!u>%f0!zT,:Q1AO2S1[!uD1!s+%Fftfs!yl~!ylJOsS1\!v}&sfpQ1IQ1Jf;Q!y%,]!x2$fp!x|/^!x|,]Q1^!s\$PQ1Qf;O1Q!xj2^!xj/Q!xe2Q!x`%:O2S1_!vE1!td1f;!sy'!tJ$Pf;!xR+Uf:!s2+\!x^A`!wc+Q1UQ1YQ1`O1S1a!s=$2Q1:Q1;Q1<!s=&bO1S1cQ1XQ1aO1S1dO2Q1cQ1d!s}3eO2S1f!uM$g00RIS1gQ1Dg00SoS1hQ1gQ1`Q1Ng00UNS1i!t,&jQ1e!zu&W3S1kg00XXS1lg00Z=S1mQ1bg00[[S1n!#5[$]5S1o!sc$Q!sc%4!sc$^ZS1p!t,%`1S1qQ1bO1!t&%1!v>$!u'$!t9$O2Q1fO2S1r!wJ&r!vN?O1fr!#9w$8f9!{2&s!{\<!{I7u!{K~!{KLOsS1t!yc&tfq!{I&<!{I-u!{I%q!{I/v!{I,uQ1v!{I,<!{I5v!{I9S1w!{L0;O2S1x!vH1!tg1f<!s|'!tM$Pf<!{L-!{X,t!z?3y!x#4sO3f0g00aTS1zQ12frO2Q1_!x+HFfv!x$~!x$LOsS1{!v=&ufrQ1If=!w;+fr!ws/|!vL%=!vL-!vX'S1}Q1{!v>4t!{?%!v9$sO2S1~Q1~i201bn0112001020000pB2120!s:01!s:%!#3K,!xR%s!{j9!#83~!#83If1OsS20!vj&rfo!{j&:!{j,21!vu%o!vu-22!{j+21Q22!{j,:!{j422!#85E9O!#=o0!ta2f:!sv&!tG%P!#7~,U!#={'Q!wT$!#4b;S23O1S24!#7x223O1O1S25Q1XQ24O1S26O2Q25Q26!y322!#=t@g!u3$!#7|$!#>$&;Q1AO2Q1wQ!}A3S27Q1NQ1iQ27O1S28!tg4!s=$9O1S2:Q1XQ1Y!s9&;O1S2<O2Q2:Q2<!s|3=!v6%kQ1lQ1mQ29Q1n!s~$o!se$Q28Q2=!wc%p!tO$qQ29O1Q!s_$!#8e%2:!s5%!w$%Q2;!s5&S2>!uy%2>!#3^8Q1[!v=4!v53!#8a8!~-1Q1Jf=!zB-?O2Q!~&%!z3%?Q1|!z3,=!#6w4|!z3F<O2Q!~b6!vo3@!wm'@O1S2A!wm4!s=$BO1S2C!wm'!s9$DO1S2EO2Q2CQ2E!s|3F!wm2B!wm-@O1Q2AQ2F!wm2BO1Q!s_$!wm'C!s5%!wm'D!s5&S2G!ud$!#4|+!#@M'w!#PQ$!tu$!s3%O2S2H!w{@!#4j6w!#8X~!#8XJOsS2I!yN&vfs!yN&>!yN-J!x}$fs!#4j-K!y],JQ2K!y],>!#4j4K!#=V92L!y''LO1S2M!y'%f0!y&'!s<$NO1S2O!y&'!s9$PO!yu4Q!xw2N!xw-LO1Q2MQ2Q!xw2NO1Q!s_$!xw'O!s5%!xw'P!s5&S2R!xw'u!#:u,tO2S2SQ2S!#:p6Q1x!}yS!wK2f>!#7T&!w1$Pf>!#7T,!#<x'2I!v$3T!vr'TO1S2U!|w4!s=$VO1S2W!vs'!s9$XO1S2YO2Q2WQ2Y!s|3Z!v~2V!v~-TO1Q2UQ2Z!v~2VO1Q!s_$!v~'W!s5%!v~'X!s5&S2[!v~2!|w+}!|w/}!|w'\!|wLFfx!|s~!|sLOsS2]!xL&wftQ1If?!#BI+t!|,1Pf?!xX-!xd'S2^!xG'^O1S2_!|;3!s<$`O1S2a!xF'!s9$b!|;5c!x;2`!x;-^O1Q2_Q2c!x;2`O1Q!s_$!x;'a!s5%!x;'b!s5&S2d!x;'v!|;-uO2S2eQ2e!|;9!x_+{!x_/{!x_'f!x_?2]!v7']O1S2g!v73!s<$hO1S2i!v7'!s9$j!v75k!v72h!v7-]O1Q2gQ2k!v72hO1Q!s_$!v7'i!s5%!v7'j!s5&S2l!v71!v,<!s:-1!#G4&!s:7!#>e52G!#:L'!#:,42R!|p+!#4fN2[!s],!}042d!uFEQ!x-52l!u}m!vMM!#EB/Q1!#DZ3!s>'g00anS2mQ1GO1S2n!#ET%!#=X4!#^w%Q1o!sQ&o!zv$!s1$!#[2%g00cPS2q!s<&r!#<E'O2S2s!y[$YQ2s!#`j%!~c&S2t!t$,2tO1!sK$!s-$!#<U%Q2r!#<V/S2u!sr'u!sr1!#C=8Q2nO!#a<8Q2oQ!u3%2r!t&'v!t&'v!tv3wQ1PQ2qQ2w!t]'2S2x!{_$mQ2x!s;+!#aaB2yO1S2zO1S2{!}\'y!#Jq$|O2Q2{Q2|!sY3}!#Gl%y!x?-Y!~v-y!~v'!t&$~Q2}!~=2z!~=-yO1Q!sJ%4O2S30!~@,30O1!sb%1O2S31Q1UQ1;Q31!s='2O2S32!#Qc%32!s=+S33O!#cQ&gQ33!s1%33!v#?O1!z_$GO1S34O3e!zs-4!s=$O1Q!s?$i217ds_slidpB0121i22!s7$trm!s7$2i23Bds_pending_buf_blk!sB$3i24;ds_head!s;+4i25;ds_prev!s;+5i26=ds_window!s=+6i27;ds_sel!s|,7i28=ds_high_water!s=$8i29;ds_bi_va!t}'9i2:9!s;%buf!s9$:i2;9ds_insert!s9$;i2<:ds_matches!s:$<i2==!u_$atic_len!s=$=i2>:ds_opt!s:+>i2?:ds_sym_en!tG%?i2@;!s:&nex!t6%@i2A>ds_lit_bufsize!s>$Ai2B8ds_depth!s8$Bi2C!vX&p_max!s;$Ci2D!s;+!tK'Di2E7!s;&!s7$Ei2F!u~$l_coun!tH%Fi2G>!s;%max_cod!tH%Gi2H=ds_d!s=1Hi2I=ds_!sT2Ii2J=!sl%tree_dl!s=$Ji2K!s=/fc!s=$Ki2L?ds_dyn_d!sV/Li2M!s?1!sX&Mi2N!s?'l!sX/Ni2O!s?1!sX&Oi2P=ds_nice!x,%!s=$Pi2Q=ds_good!s=-Qi2R!w[$trategy!s;$Ri2S8ds_leve!t<%Si2TA!x}$x_lazy!sh-Ti2UC!sA&chain_leng!w{&Ui2V>!{@'!s>-Vi2W<ds_lookahea!y8%Wi2X>!z3'_sta!zK&Xi2Y!ts&!s;,Yi2ZB!sS+availabl!w\%Zi2[=!tE'!ty,[i2\?!sY+!t]-\i2]!xz%ock!tG-]i2^!|f$ash_shif!s=%^i2_<!s='mas!};%_i2`!s<+bit!|C%`i2a!s<+!{E+ai2b8!}$%_!tQ%bi2c!zs&!v'%ci2d7!u:&!s7$di2e>!~o,!sr+ei2f9!s>+!s9$fi2g!s9$!tl,gi2h!s9%!ti+hi2i!s9%!sr+ii2j!{L$ast_flus!tk%ji2k9ds_metho!tm%ki2l:ds_gzinde!}D%li2m9!s:$!u<+mi2n7ds_wr!}B&ni2o:!#5s+!s:$oi2p>!#6/,ou!w-%pi2qC!#6G1!ty+qi2r>!sC1!s>$ri2s9!#4T%u!u_%s!#{&~!#{&Ni2t1dn0112t0001s112s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121i2u1!w3%uo").
Qed.

(** a flush with no room keeps NR and the pending count *)
Lemma NR_flush : forall s, NR s -> NR (flush_pending s) /\ ds_pending (flush_pending s) = ds_pending s.
Proof.
  intros s (A & P & Z & B).
  pose proof (ZdDeqEarlyU.flush_pending_counts s ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (F1 & F2 & _ & _ & _ & F6).
  assert (BB : ZArmsD.dslp_bit_bytes (ds_bi_valid s) = 0).
  { unfold ZArmsD.dslp_bit_bytes. destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia|].
    destruct (Z.leb_spec 8 (ds_bi_valid s)); [lia | reflexivity]. }
  rewrite BB, A in F1. rewrite A, BB in F2.
  assert (E : ds_pending (flush_pending s) = ds_pending s) by lia.
  split; [| exact E]. unfold NR. rewrite fp_pbs, E. split; [lia|]. split; [lia|]. split; [lia | exact F6].
Qed.

Lemma NR_put : forall s v, NR s -> ds_pending s < ds_pending_buf_size s -> NR (put_byte s v).
Proof. intros s v (A & P & Z & B) L. destruct s; cbn in *. unfold NR; cbn. lia. Qed.

Lemma NR_hcrc : forall gzh s b, NR s -> NR (hcrc_update gzh s b).
Proof. intros gzh s b H. unfold hcrc_update, crc_pending. destruct (_ && _); [destruct s; exact H | exact H]. Qed.

(** the NAME / COMMENT loop with no room: a full buffer's flush check returns, so a finished loop kept NR *)
Lemma str_loop_NR : forall n gzh str s beg s2 beg2, NR s -> str_loop n gzh str s beg = inl (s2, beg2) -> NR s2.
Proof.
  induction n as [|n IH]; intros gzh str s beg s2 beg2 H E.
  - cbn [str_loop] in E. injection E as <- <-. exact H.
  - cbn [str_loop] in E. destruct (Z.eqb_spec (ds_pending s) (ds_pending_buf_size s)) as [Q|Q].
    + pose proof (NR_flush (hcrc_update gzh s beg) (NR_hcrc gzh s beg H)) as (_ & Ep).
      assert (Pn : negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0) = true).
      { rewrite Ep. destruct H as (_ & P & _). apply negb_true_iff, Z.eqb_neq.
        unfold hcrc_update, crc_pending. destruct (_ && _); [destruct s; cbn in *; lia | lia]. }
      cbv beta iota zeta in E. rewrite Pn in E. cbv beta iota in E. discriminate E.
    + cbv beta iota zeta in E.
      assert (H1 : NR (put_byte (set_gzindex s (ds_gzindex s + 1)) (buf_get str (ds_gzindex s)))).
      { apply NR_put; [destruct s; exact H|]. destruct H as (_ & P & _). destruct s; cbn in *; lia. }
      destruct (buf_get str (ds_gzindex s) =? 0).
      * injection E as <- <-. exact H1.
      * exact (IH _ _ _ _ _ _ H1 E).
Qed.

Lemma NR_status : forall s v, NR s -> NR (set_status s v). Proof. intros s v H. destruct s; exact H. Qed.
Lemma NR_adler : forall s a, NR s -> NR (set_strm s (cset_adler (ds_strm s) a)).
Proof. intros s a H. destruct s; exact H. Qed.
Lemma NR_gzindex : forall s v, NR s -> NR (set_gzindex s v). Proof. intros s v H. destruct s; exact H. Qed.

Definition hstat3 (st : Z) : Prop := st = NAME_STATE \/ st = COMMENT_STATE \/ st = HCRC_STATE.

(** EXTRA_STATE with no room: the copy loop's first check returns when the field does not fit; otherwise the field
    is copied whole and NR stays *)
Lemma extra_NR : forall gzh s, NR s -> (ds_status s = EXTRA_STATE \/ hstat3 (ds_status s)) ->
  snd (deflate_extra_state gzh s) = None -> NR (fst (deflate_extra_state gzh s)) /\ hstat3 (ds_status (fst (deflate_extra_state gzh s))).
Proof.
  intros gzh s H S E. unfold deflate_extra_state in *.
  destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; cbn [negb] in E |- *.
  2: { split; [exact H|]. destruct S as [S|S]; [contradiction | exact S]. }
  destruct (gzh_extra gzh) as [l|]; cbn [fst snd] in E |- *.
  2: { split; [apply NR_status; exact H | left; reflexivity]. }
  set (lft := wrap32 (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)) in *.
  assert (L0 : 0 <= lft).
  { subst lft. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
    apply Z.mod_pos_bound. lia. }
  clearbody lft.
  cbn [extra_loop] in E |- *.
  destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + lft)) as [LT|GE].
  - (* the field does not fit: copy, flush with no room, return *)
    exfalso. revert E. cbv beta iota zeta.
    match goal with |- context [flush_pending ?T] => assert (H1 : NR T) end.
    { apply NR_gzindex, NR_hcrc. destruct H as (A & P & Z & B). unfold copy_extra.
      destruct s; cbn in *. unfold NR; cbn. lia. }
    match goal with |- context [flush_pending ?T] =>
      pose proof (NR_flush T H1) as (_ & Ep);
      assert (Pn : negb (ds_pending (flush_pending T) =? 0) = true)
        by (rewrite Ep; destruct H1 as (_ & P & _); apply negb_true_iff, Z.eqb_neq; lia);
      rewrite Pn end.
    cbn. intros E'. discriminate E'.
  - (* the field fits: copied whole *)
    cbv beta iota zeta. split.
    + apply NR_status, NR_gzindex, NR_hcrc. destruct H as (A & P & Z & B). unfold copy_extra.
      destruct s; cbn in *. unfold NR; cbn. lia.
    + left. reflexivity.
Qed.

Lemma str_state_NR : forall gzh s,
  NR s -> hstat3 (ds_status s) ->
  snd (deflate_name_state gzh s) = None ->
  NR (fst (deflate_name_state gzh s)) /\ (ds_status (fst (deflate_name_state gzh s)) = COMMENT_STATE
                                          \/ ds_status (fst (deflate_name_state gzh s)) = HCRC_STATE).
Proof.
  intros gzh s H S E. unfold deflate_name_state in *.
  destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X|X]; cbn [negb] in E |- *.
  2: { split; [exact H|]. destruct S as [S|[S|S]]; [contradiction | left; exact S | right; exact S]. }
  destruct (gzh_name gzh) as [l|]; cbn [fst snd] in E |- *.
  2: { split; [apply NR_status; exact H | left; reflexivity]. }
  match goal with |- context [str_loop ?n gzh ?str s (ds_pending s)] =>
    destruct (str_loop n gzh str s (ds_pending s)) as [[s1 beg1]|s1] eqn:EL end;
    cbn [fst snd] in E |- *; [|discriminate E].
  pose proof (str_loop_NR _ _ _ _ _ _ _ H EL) as H1.
  split; [apply NR_status, NR_gzindex, NR_hcrc; exact H1 | left; reflexivity].
Qed.

Lemma cm_state_NR : forall gzh s,
  NR s -> (ds_status s = COMMENT_STATE \/ ds_status s = HCRC_STATE) ->
  snd (deflate_comment_state gzh s) = None ->
  NR (fst (deflate_comment_state gzh s)) /\ ds_status (fst (deflate_comment_state gzh s)) = HCRC_STATE.
Proof.
  intros gzh s H S E. unfold deflate_comment_state in *.
  destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X|X]; cbn [negb] in E |- *.
  2: { split; [exact H|]. destruct S as [S|S]; [contradiction | exact S]. }
  destruct (gzh_comment gzh) as [l|]; cbn [fst snd] in E |- *.
  2: { split; [apply NR_status; exact H | reflexivity]. }
  match goal with |- context [str_loop ?n gzh ?str s (ds_pending s)] =>
    destruct (str_loop n gzh str s (ds_pending s)) as [[s1 beg1]|s1] eqn:EL end;
    cbn [fst snd] in E |- *; [|discriminate E].
  pose proof (str_loop_NR _ _ _ _ _ _ _ H EL) as H1.
  split; [apply NR_status, NR_hcrc; exact H1 | reflexivity].
Qed.

(** HCRC_STATE with no room returns: at its room check, or at the final flush check *)
Lemma hcrc_NR : forall gzh s, NR s -> ds_status s = HCRC_STATE -> snd (deflate_hcrc_state gzh s) <> None.
Proof.
  intros gzh s H S. unfold deflate_hcrc_state.
  rewrite (proj2 (Z.eqb_eq _ _) S). cbn [negb].
  assert (FIN : forall t, NR t -> snd (let x := flush_pending (set_status t BUSY_STATE) in
                                      if negb (ds_pending x =? 0) then need_room x else (x, None)) <> None).
  { intros t Ht. cbv zeta. pose proof (NR_flush (set_status t BUSY_STATE) (NR_status t _ Ht)) as (_ & Ep).
    assert (Pn : negb (ds_pending (flush_pending (set_status t BUSY_STATE)) =? 0) = true).
    { rewrite Ep. destruct Ht as (_ & P & _). apply negb_true_iff, Z.eqb_neq. destruct t; cbn in *; lia. }
    rewrite Pn. unfold need_room. cbn. discriminate. }
  destruct (negb (gzh_hcrc gzh =? 0)).
  - destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + 2)) as [LT|GE].
    + pose proof (NR_flush s H) as (_ & Ep).
      assert (Pn : negb (ds_pending (flush_pending s) =? 0) = true).
      { rewrite Ep. destruct H as (_ & P & _). apply negb_true_iff, Z.eqb_neq. lia. }
      cbv beta iota zeta. rewrite Pn. unfold need_room. cbn. discriminate.
    + cbv beta iota zeta. apply FIN.
      assert (H2 : NR (put_byte (put_byte s (Z.land (cs_adler (ds_strm s)) 255))
                         (Z.land (Z.shiftr (cs_adler (ds_strm s)) 8) 255))).
      { apply NR_put; [apply NR_put; [exact H | lia] | destruct s; cbn in *; lia]. }
      apply NR_adler. exact H2.
  - cbv beta iota zeta. apply FIN. exact H.
Qed.

(** the header pass from a header state with no room never goes on *)
Theorem hdr_some : forall gzh s, NR s -> (ds_status s = EXTRA_STATE \/ hstat3 (ds_status s)) ->
  snd (Defl6x_G.hdr_x gzh s) <> None.
Proof.
  intros gzh s H S. unfold Defl6x_G.hdr_x.
  assert (NG : (ds_status s =? GZIP_STATE) = false).
  { apply Z.eqb_neq. destruct S as [S|[S|[S|S]]]; rewrite S; discriminate. }
  rewrite NG. cbv beta iota. unfold Defl6x_G.from_extra.
  pose proof (extra_NR gzh s H S) as EX.
  destruct (deflate_extra_state gzh s) as [s1 [rc|]]; cbn [fst snd] in EX |- *; [discriminate|].
  destruct (EX eq_refl) as (H1 & S1). unfold Defl6x_G.from_name.
  pose proof (str_state_NR gzh s1 H1 S1) as NM.
  destruct (deflate_name_state gzh s1) as [s2 [rc|]]; cbn [fst snd] in NM |- *; [discriminate|].
  destruct (NM eq_refl) as (H2 & S2). unfold Defl6x_G.from_comment.
  pose proof (cm_state_NR gzh s2 H2 S2) as CM.
  destruct (deflate_comment_state gzh s2) as [s3 [rc|]]; cbn [fst snd] in CM |- *; [discriminate|].
  destruct (CM eq_refl) as (H3 & S3). exact (hcrc_NR gzh s3 H3 S3).
Qed.
