(*         (Part D, FG,           ): the result facts ZdDeflTopU.dfacts asks for, at gzhead <> 0, from FG's state
   invariant (ZdDeflInvGU.DIG / ZdDeflInvG7U.DIGc):
   - DI of the normalized state [hn s] gives the facts that read neither the status nor the held bits (copies of F0a's
     ZdDeflFacts0U.post_twin_scalars / model_bytes0 / post_m0 at DI, moved to [hn s] field by field, [hn_keep]);
   - the status and the bits come from DIG's own conjuncts, and INIT_STATE is excluded at the result ([ni_core_g]: a
     call that starts outside INIT_STATE never enters it);
   - zpost_ok from the result's in-call record (dcall), the twin's through DREL's dcoreq (as F0a's twin_zpost0);
   - block_start's 64-bit floor from DI (DI_dwf), so FG needs no BSL premise. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflInvCore DeflInvMain DeflateHpk DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U ZdDeflInvG5U ZdDeflInvG6U
  ZdDeflInvG7U ZdDeflInvG8U ZdDeflInvG9U ZdDeflInvG10U ZdDeflInvG11U ZdDeflInvG12U.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdDeflPostU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqEarlyU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdHdrpU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflResGU () := KReplay.lz_vm "#$AbI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/f:!t/&Inv2DII47Corelib4Init5Logic3and00I!t;q4dcfg!s|t5dinvR00K!u>+7Numbers7BinNums1Z02!sD=8positive01!sKG3!t6@!si-!vl$9Datatypes4bool01!x-r3zinC;!syU4D17b2DU2Zd6ZdRepU:dsk_ranges!swb;ZdDeflPostU6dinv_m!yz82eq00I!vl?!{Th!|]0:ds_pending!t&t>!t&,_out!t-t;ds_bi_valid!t't9!t'%buf!u-xstrstar!v3u<ds_lookahea!v4u=ds_high_water!w;xinse!v6v>ds_lit_bufsize!u1xw_!t%xC!|V-buf!t3l6ZIface3ar!x8h4Prog3blkI!#8A:6option!#;8h!vA05cstrm00K!{Wu!s3%!#?U%!#:m2!#>[,!sA92eq!#;&s7di!x~$C56Stdlib6ZArith6BinInt1Z2le!tAw!#7ji!s}-6!s}$p!u?<3ad!u\=3mul!#@/F2!u'r5di_bv!s{wb!x@>t!u~=pow!w^vstr!y[vlook!vYvsl!s{vh!vuwinsC!#3/66eq_ind!#EAhResGU<st!#F>$_ch!w:s8cf_check!#<6wstatus!u%vwbits!u%xw_!t%k!u%3!#>+j!zF/!s~$z!v#t>ds_windo!#A?l!v+2h!x/x<ds_hash!x2w6cf_lbs!#7d<sub!tAvpb!u?s7cf_wrap!#UE?3!wbt7ds!tE$!ycvlevel!u#t8ds!t$&!#8568!#85$_r!y#<=pow_le_mono_r!#Y5<list01I4!sm&9micromega:ZM!s1';!t&%!uM$!#VY-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!#Hy$!tXK!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!w-8!sx-=!sx0C!xo<4fi!#KT=>pow_pos_nonneg!#^974True00!sj<:pow!sf9!uI,:comparison!sp>7!sL%e!{S@2!{5F8!sJF5!sJF3!yxE2!yxI3K!#T#B2!t:E4!#:H<opp!sfE6!sIE7!#99=N!#hh-!#4U7!u:7!#5I:!vWE5Psatz!u+8!sO85!sOK7!sOK!uf=3nat!sEC1!v+N1!{Z@!zFF!sIF!v>L4!sr>3Pol!#6UJ1!#D<tFINISH_STATE!#?]nHpkEhpk_run_compress_func!#7L<prod!#u:pHpk3hpkC!yl<fst!#`,f9!t>&Lz;block!#wVn7!t&&A!vh4!uM=or!#H5g!uM,?!uM-_eqbK!vS}1!t&~!#9'<!z;%1!#8^<eqb!}3ucs_avail!#s8w7!#q0$m!vn~4!u't:set!#Xam!#T`0set_last_flush!#?#C!#6lg!#n6%4Z_OK!wP~2!~Nq=!v@$!#{sn!u~&?Z_PARTIAL_FLUSH!t%g5T!s<$tr_align!#5m;4negb!uBn7Z_BLOCK!syn<Z_FUL!v:n!xA,:clear_hash!w;m?tr_stored_!zL$!~ny!#{ly?set_!|S+!$$,v!#4{$!$%3\!#i^$7ZdHdrpU5hp_s!snf7hpk_sl!$'rg!#BH,<hpk_!};+!t&qAhpk_!#4Bs!t/-C!u3&!{3s!t1->hpk_!};a!x67ss!spkb!spf8!sp$in!#=Tg>Ref!v^'dr5!#;7$s_body".
Local Open Scope Z_scope.

(** a state that passes deflateStateCheck has one of the eight legal statuses (F0a's status_range_of_check) *)
Lemma st_range_chk : forall s, deflateStateCheck s = false -> 0 <= ds_status s < 2^31.
Proof.
  intros s H. unfold deflateStateCheck in H. cbv zeta in H.
  apply negb_false_iff in H. repeat rewrite orb_true_iff in H.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat destruct H as [H|H]; apply Z.eqb_eq in H; lia.
Qed.

(** the fields [hn] keeps *)
Lemma hn_keep : forall s,
  ds_pending (hn s) = ds_pending s /\ ds_pending_out (hn s) = ds_pending_out s /\ ds_wrap (hn s) = ds_wrap s
  /\ ds_strstart (hn s) = ds_strstart s /\ ds_w_bits (hn s) = ds_w_bits s /\ ds_hash_bits (hn s) = ds_hash_bits s
  /\ ds_level (hn s) = ds_level s /\ ds_pending_buf_size (hn s) = ds_pending_buf_size s
  /\ ds_lookahead (hn s) = ds_lookahead s /\ ds_window_size (hn s) = ds_window_size s
  /\ ds_high_water (hn s) = ds_high_water s /\ ds_insert (hn s) = ds_insert s
  /\ ds_strategy (hn s) = ds_strategy s /\ ds_last_flush (hn s) = ds_last_flush s
  /\ ds_nice_match (hn s) = ds_nice_match s /\ ds_match_available (hn s) = ds_match_available s
  /\ ds_matches (hn s) = ds_matches s /\ ds_block_start (hn s) = ds_block_start s
  /\ ds_sym_next (hn s) = ds_sym_next s /\ ds_lit_bufsize (hn s) = ds_lit_bufsize s
  /\ ds_sym_end (hn s) = ds_sym_end s /\ ds_window (hn s) = ds_window s /\ ds_pending_buf (hn s) = ds_pending_buf s.
Proof. intros s. unfold hn, ZdDeflInvGU.hs. destruct (hz s); unfold zb, sg; destruct s; repeat split. Qed.

(** the scalar result facts at DI (F0a's post_twin_scalars without the twin) *)
Lemma scal_DI : forall s1, DI s1 -> ZdRepU.dsk_ranges s1 /\ ZdDeflPostU.dinv_m s1.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflResGU ()) [] "#'Qap%1p%2p%3p%4p%5p%6p'2p'3g0000S10g001Qf0O1g002cS11g003>S12f1!s:$4TS13g005kS14g006IS15g006nS16O1O1S17g007SS18g0081S19g008QS1:f1O1O4S1;Q!s}$9dS1<f2!s}$;5S1=f2O1O2f0Q12f3O1Q13Q17Q18Q19Q1:f4O1O4Q1!sE$0O1Q!sn'<GS1>g00<aS1?g00=?S1@Q1:!su$1Q1@!s/$3Q11Q1>Q!sI$>[S1A!sI-A!sI5@;S1B!sI-B!sI5AXS1C!sI-C!sI5C3S1D!sI-D!sI5DPS1E!sI-E!sI5EnS1F!sI-F!sI5GMS1G!sI-G!sI5HhS1H!sI-H!sI5JHS1I!sI-I!sI'!sF&KcS1J!sF-J!sF%O2!s$5i201IpB1120i211C!s1$1f5!so%MHS1KQ1?!s%CK!s+'!sSG!s%;K!s%4!sA2!s2+!sn?g00NWS1Lg00OdS1MQ1LO1Q!s-:g00PF!s^$2g00Q_S1Nfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Os!|g4Q1Nfs!tl~!tlLOsO1O4g00S@S1O!z3%Q!~%$Q1Nft!ts~!tsLOsS1PO1S1QO1!ti$!s3$R!|T-Q1AQ!sD%A!sD&SO3S1T!sG-B!sG&B!sG&UO3S1V!sG-C!sG&C!sG&WO3S1X!sG-D!sG&D!sG&YO3S1Z!sG-E!sG&E!sG&[O3S1\!sG-F!sG&F!sG&]O3S1^!sG-G!sG&G!sG&_O3S1`!sG-H!sG&H!sG&aO3S1b!sG-I!sG&I!sG&cO3S1d!sD'J!sD&J!sD&eO3S1fO2S1gO2S1hO2S1iO2S1jO2S1kO2S1lO2S1mO2S1nO2g00S[S1o!ss$RO2Q1OQ1TQ1nQ!s:&S!s:&VQ1m!s:'U!s:&XQ1l!s:'W!s:&ZQ1k!s:'Y!s:&\Q1j!s:'[!s:&^Q1i!s:']!s:&`Q1h!s:'_!s:&bQ1g!s:'a!s:&dQ1f!s:'cO2!s1'eO2O4!s$5pB0120!s+$1i227ds_slid!s7$2i23!s7$trm!s7$3i24Bds_pending_buf_blk!sB$4i25;ds_head!s;+5i26;ds_prev!s;+6i27=ds_window!s=+7i28;ds_sel!s|,8i29=ds_high_water!s=$9i2:;ds_bi_va!t}':i2;9!s;%buf!s9$;i2<9ds_insert!s9$<i2=:ds_matches!s:$=i2>=!u_$atic_len!s=$>i2?:ds_opt!s:+?i2@:ds_sym_en!tG%@i2A;!s:&nex!t6%Ai2B>ds_lit_bufsize!s>$Bi2C8ds_depth!s8$Ci2D!vX&p_max!s;$Di2E!s;+!tK'Ei2F7!s;&!s7$Fi2G!u~$l_coun!tH%Gi2H>!s;%max_cod!tH%Hi2I=ds_d!s=1Ii2J=ds_!sT2Ji2K=!sl%tree_dl!s=$Ki2L!s=/fc!s=$Li2M?ds_dyn_d!sV/Mi2N!s?1!sX&Ni2O!s?'l!sX/Oi2P!s?1!sX&Pi2Q=ds_nice!x,%!s=$Qi2R=ds_good!s=-Ri2S!w[$trategy!s;$Si2T8ds_leve!t<%Ti2UA!x}$x_lazy!sh-Ui2VC!sA&chain_leng!w{&Vi2W>!{@'!s>-Wi2X<ds_lookahea!y8%Xi2Y>!z3'_sta!zK&Yi2Z!ts&!s;,Zi2[B!sS+availabl!w\%[i2\=!tE'!ty,\i2]?!sY+!t]-]i2^!xz%ock!tG-^i2_!|f$ash_shif!s=%_i2`<!s='mas!};%`i2a!s<+bit!|C%ai2b!s<+!{E+bi2c8!}$%_!tQ%ci2d!zs&!v'%di2e7!u:&!s7$ei2f>!~o,!sr+fi2g9!s>+!s9$gi2h!s9$!tl,hi2i!s9%!ti+ii2j!s9%!sr+ji2k!{L$ast_flus!tk%ki2l9ds_metho!tm%li2m:ds_gzinde!}D%mi2n9!s:$!u<+ni2o7ds_wr!}B&oi2p:!#5s+!s:$pi2q>!#6/,ou!w-%qi2rC!#6G1!ty+ri2s>!sC1!s>$si2t9!#4T%u!u_%t!#Cw~!#CwNi2u1dn0112u0101s112t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:12912812712612512412312!uV%2!#?Y,@Q1:f5!#O]&5!#LM/Q!#OX$!sD&A!sD4B!sD-B!sD4C!sD-C!sD4D!sD-D!sD4E!sD-E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!#B\'!sA+J!sA%!#O'6!vy36!vy'6!vy7!sD&A!sD4B!sD-B!sD4C!sD-C!sD4D!sD-D!sD4E!sD-E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!vy-!sA&J!sA%!vw:<f7O1Q1=f7!#XF&!w1-8!w1'8!w179!w1'9!w17!sD&B!sD4C!sD-C!sD4D!sD-D!sD4E!sD-E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!w1-!sA&J!sA%!{&@!vY$:!vY':!vY7!sD&B!sD4C!sD-C!sD4D!sD-D!sD4E!sD-E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!vY-!sA&J!sA%!zb:;O!zb$;!zb1!vi$<!vi'<!vi7=!vi'=!vi7!sD&C!sD4D!sD-D!sD4E!sD-E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!vi-!sA&J!sA%!zB>!v9$>!v9'>!v97!sD&C!sD4D!sD-D!sD4E!sD-E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!v9-!sA&J!sA%!yz8?O!yz$?!yz1!vI$@!vI'@!vI7A!vI'A!vI7!sD&D!sD4E!sD-E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!vI-!sA&J!sA%!yZ<!uq$B!uq'B!uq7!sD&D!sD4E!sD-E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!uq-!sA&J!sA%!y:6CO!y:$C!y:1!v%$D!v%'D!v%7E!v%'E!v%7!sD&E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!v%-!sA&J!sA%!xr:!uQ$F!uQ'F!uQ7!sD&E!sD4F!sD-F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!uQ-!sA&J!sA%!xR4G!xR%G!xR1!ua$H!ua'H!ua7I!ua'I!ua7!sD&F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!ua-!sA&J!sA%!x28!u1$J!u1'J!u17!sD&F!sD4G!sD-G!sD4H!sD-H!sD4I!sD-I!sD'!u1-!sA&J!sA%!wj2K!wj%K!wj1!uA$L!uA'L!uA7M!uA'M!uA7!sD&G!sD4H!sD-H!sD4I!sD-I!sD'!uA-!sA&J!sA%!wJ6!ti$N!ti'N!ti7!sD&G!sD4H!sD-H!sD4I!sD-I!sD'!ti-!sA&J!sA%!w&0O!w&%O!w&1!ty$P!ty'P!ty7Q!ty'Q!ty7!sD&H!sD4I!sD-I!sD'!ty-!sA&J!sA%!vb4!tI$R!tI'R!tI7!sD&H!sD4I!sD-I!sD'!tI-!sA&J!sA%!vB-S!vB%S!vB1!tY$T!tY'T!tY7U!tY'U!tY7!sD&I!sD'!tY-!sA&J!sA%!uz2!t%$V!t%'V!t%7!sD&I!sD'!t%-!sA&J!sA%!uZ+W!uZ%W!uZ1!t9$X!t9'X!t97Y!t9'Y!t94!sA&J!sA%!u:0!sa$Z!sa'Z!sa4!sA&J!sA'!tr$[!tr%[!tr1!sq$\!sq'\!sq4]!sq']O1O3g00T5!$'s/^O1fYO5g00ULS1p!s?$@!s?&O1O2g00Uh!sX0_O1fZO5Q!sS&A!s:&!sS&W?!sS0`O1f[!sS$g00XUS1qg00Y2S1rQ14g00YOS1sQ!s%&6O1O1S1tO1S1uO1S1vQ1q!t0&`!u>%@!s2+!y,%B!s6-Q1rQ1v!s+$H!sY-4Q!sx%w!|]%g00Z4!tr0aO1f\O5!w,$!uJ%B!s=&O1S1xO2!s=$x!sp$sQ!th%yO1S1z!sv&[I!sv0bO1f]!sv0C!s=&O1S1{!sY$\^S1|Q1{g00]:S1}!t''!uy&~Q1zO2S20!t0&]W!t00cO1f^!wI,D!s:&!wI&^m!sS0dO1f_!sS,E!s:&!sS&`D!sS0eO1f`!sS&q!t$&e!vf%E!s2+!w1&~!z<&!s:&!su$aY!su0fO1fa!v%0F!s=&O1S2!so$pQ21!su0f!su'!sw$bn!sw0gO1fb!sw0G!s=&O1S22!sw&2!u0&g!th-dDS23!{~$!yZ$h!uK%?!sm%f0O2S24i2v1zpB012vS25f9Q1@fh!v]$6!t='!s7$O2Q!sr&!zZ$i!sr$!sW%Afi!ye$!sW+!s7$!sW,!tK$j!tK/q!zv'!{Q'k!uC%6f0!{J-!s;&7!{M5!s@$Q!{E%S28O2!u7%!u4%j!wG$6!t79!tU&!sL$!t9-jO!|]8j!t6-!uF+26!u=5f0Q1@fl!sz0l!u5%9!s}5l!u50:!u5+0Q1Afk!{O$!u56fk!u0%k!t4&!v7$28!tf,9!v}8fm!s]%m!s]%S2;!#iO$!ta1m!t{%<!uc+!ta,BflO1f[!ta8l!t&%!uo,!s1%Q2:!te,<!te9n!sa%n!sa,n!wI0f0!tZ6HfmO1fD!tZ+2;Q1B!uQ%!uH/!uj%!w}1!w[%n!zE+1Q24Q1pf0!#3~%=!t6+<!t[&f]O6!#5x-!to'p!s2&!s_$!t-,CQ1:fo!t-2|f0Q2!|x$>!t-/CfoO1fZ!t-0!s:$O2Q1|!s2&!s_$!t-,!~=$p!}-'<Q1DfpO1fW!}-,!s7$!sW,EQ1:fq!sW-EfqO1fT!sW,!s7$!t02r!}_0f0!sn&s!y7%?!#5_1!s=$O2S2@!uU/DfrO1fY!yI,!s7$!sp&rO!#6N4!s:&!yK,?!yK-DftO1!zs+!sY't!t_%A!y71EfsO1fV!tH/s!tH$!tx$2Q2@!t2,A!t20u!sM%u!tj,!#5x$B!t,/I!tY$G!t,/t!s^%t!uJ0!s5%!vx,FQ1:!t%$!z:4!uH-v!uH%C!{[0>Q1Ffu!w}'!#9J+!tw'p!s2&!sp0u!vm'!uc,C!tG&!sf+w!sf-wO1Q2B!vh1IfvO1fI!tD2v!s\-v!tD-!s?%!zm4w!ui-1!#:[,x!ua%D!sr%2D!#8F$!tK&?Q1Dfw!#5]&!s_1!sw$S2E!s_&E!sQ&!u`/D!w%3Dfy!sH%!uS,GfxO1fS!t-1!td$!uS%!s2$Q1D!s9%!#<;$`fyg00f8fyfu!t>$!sa'g00gPS2F!t5%Q1|Q!s2%Q1}!v;$4Q15!s%-!#@~$2GO1S2HO1S2IO1S2JO2S2K!t:&hkfzfv!t1,!sh%tO1S2LO1S2Mg00jCS2Nfz!u%'!s2%Q14Q!s{%O!sq&k^f{fwO2!#Gc'f{!th+2Nf{!uV$3g00m6f|fx!sO'g00nLS2Pf|!xS/|!sT+olf}fy!tp,vg011DS2Qf}!t`+!s2$!#5{%g012bf~fz!tX,Hf~!tX'g0148S2RQ2Q!s;%4!vE%2!t<%14Up+01@f{!sd,J!s8$!tk&H!s3+w!sX&5kp+01Af|!tq'g017BS2S!#EI,2Tg017`S2!t+$A!u-+!s5'Q1~!u1&99p+01Bf}!xd01:QS2V!s@$!sb+!s5'Q2M!sb&;kS2W!u%$!w:&p+01C!sW%?!z`&!s@%OO2S2X!ze'S2Yg01<IS2Z!s^0Q2Og01=0S2[g01=PS2\O1g01><S2]Q!s3'\S2^Q1?!s3$?:S2_!s3+XS2`g01@<S2a!s;'@gS2bg01AFS2cQ2cg01AfS2dg01BFS2e!y#$1C1S2f!u'$8O2S2gg01CTS2hQ!s<&~O2S2iO4g01D;S2jO7g01D[Q!t6&Q2dO2S2kg01E=f0f2Q1og01EoS2lQ19!xI%2lg01FOf0f!|p$9O3dg01G;!tE%f1O3O4S2mi2w4__ffpB212wi2x8__varmap!s8$xi2y5__wit!s5$yQ1|!~A$!tp$nf0i2z7__arith!sG$zS2og01GZS2p!w3$!}D$qQ2n!~{&2J!~7%18Q2KO2pB1000S2r!s/'s!#3K&!t0$tg01HBS2ug01H^S2v!sz%f1O3pB0000i2{2Ha!xV${S2wQ2tQ2u!t9'!t-+pB1!sF$xQ!td%!#@6$y!td,1z!td,0!td,z!s/'{!t#&!tO%1z!tO,!tI'|!tI10!tI3}!tI&!}Q$p+01G!}T1!v@-!sH'H!sH2!wA&}!sm0I!~C2!tE,000!u+0!sY+J!sY/S2~!uC3!u@0!t=&~!t%0!sK$p!|[,I!};$!u8,N!t5&!u'3!s>$K!tx%!tv=!sL$LO1!tfG!sR'O2S3!w:2f1!{}%IBg01Ih!yk'!tw$eS31O1S32!u$0K!u$-!st,f4Q!sS%3!wg3L!vg034!wj;M!sN15O2S36!y|+37f7!t0&8Q2zf:!s3&9Q2rp-0Q1?Q2[Q2\O1Q!#4E+JIS3:Q1?f!sx$;Q!#4E+JgS3<!#30+bQ2c!s%$dg01KKS3=!sB;oS3>!sB7f3O6S3?Q2`!sD7Q!#5&&LSS3@Q1?Q16O2S3Ag01M6S3B!#5&%2OO2S3CO4Q2jO7S3DO7S3Eg01M]S3FQ2cO1Q3DO8Q2kQ2m!#4<$!#40$!#4#$i2|4__x1!xy$|i2}4__p!s4%}!vD&11f1!#8U$!#=J$S3GQ1pf1!s5$!y0-|!s+$}f0Q1pQ2M!xk&P!{&%!s2'fDO3!#5$$i2~6__sat9!s6$~i30!s6%7pB2130i31!s6%5!s6$1i32!s6%!sf$32i33!s6%2!s6$!s<+4!s<%4!s6$4!sb'5!s<%6!s6$5!t0'6!s<%8!s6$!sB$2~O5Q1I!#:i%f6!#Go%!s7'Q2XO2Q!#;u/!zL'D!zL1HO2Q2YQ!#;b$3HQ2OQ2o!~<'!w{$I!~8-O!#5~+X!{$,J!s/'K!~$1O!#5~33L!#5~0X!#5~13MQ2qQ2sQ2wQ2xQ2yQ2{Q2|Q!#6>+~!#6&7K!uK1N!}A234!#3y?35!#3r?!}c,!#5R5L!#5R6M!#5R9N!#5RGO!#5RMO!ug%!{H1{Q!#501N!#50-!sR+S3PQ!#5+4O!vi1Q!#5+:P!sN1RO2S3S!t%'Q38Q2zQ39Q2rf=!#5$%TQ3J!#5$8Q!#4q+Q!#4l8Q!#4g8Q!#4GAQ3AQ!#42'1zO2!#4/'UO7S3VQ!#4&&!#54AN?!ss&!sp&!#<`'3Q3BQ!#5-'!#4n<!#4f$!#4^42=O2S3WQ1pQ2Rf!vp-!#4d?1v!wK&T!sQ%!s2'fE!#4d'377!#3|$!#3K$7i38!s7&!#40$8i39!s7&1!s7$9i3:!s7%19!s7$:i3;!s7&!#5A$;i3<!s7&!#4N$<!s='=!s=&!#4O$=!se'>!t/&0!s7$>!t5'?!s=&!#5g$?!t]'@!s=&!#5b$@!u,%O5!#K[%DO1f4!#5<%!s7'!#5<$1OQ11!#Kb'NbQ2KO1S3XQ2Fp+01E!z^%Y!#P]$!s8&Q2KO2S3ZO2S3[!se+!{L$@!s[-\!{a$!s8'!#Q=,!#n2$yO1S3]O1S3^O1S3_O2S3`O2S3aO2S3b!s~,3XQ1B!s~-c!s~$B!t[1dO2S3e!s[0!#MX$!s[&f!u8$U!s[1gO2S3h!u81D!s[-i!t8$D!s[1jO2S3k!s[0!#3-$!s[&l!t8$N!s[1mO2S3n!s[1Q!s[-o!s[$Q!s[1pO2S3q!uG-V!sX-r!sX$V!sX1sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2!tU,2T!vD1{Q!#Q0'E!#Q0%S3|O2S3}!u21!tX/~Q!#Q%'!tX$MO2S40O2S41!vy1!x3-4!#cG%!t8+zO2S43O2S44!s[1C!s[-5!wV$!s8'!#cX$46O2S47!sX-A!sX-8!s>'q!s>,!zd/!#Tp%!sT&9Q11Q3i!tO1E!sG-:!tO$E!w;04;O2S4<!sX'!yD,P!s_-=!sz1!|j-4>!s;$F!s]8?O2S4@!s_-G!sC-A!s;$!s8'!zx04BO2S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2S4!u<$L!~k%3[Q3z!s/$YQ3ZQ3IQ3KQ3LQ!#?BC3NO2S4MQ2nQ37!#;i%4N!#M[8N!#;D/4!#@x44P!#=J54O!#M^2S4Q!#?5/M!sv%R!tS$P!tS'S!#>d5P!#>d4S4T!#>g;P!t#%U!tM3V!#>j2OO!#>j+!sU,S4W!#>j+3R!#>S:Q!#QE8S4X!#>P-Q!#>Iw!#>F?2gQ3BQ3A!#>>&4YQ3?O7S4Z!#>AJO!$~^$1ObS4[!sy$ig01PES4\Q2IO1O3S4]O2!t52^!#>QHS4_!#>T'Q24f!wr$`Q1pQ3X!s3%a!#>J4S4bf0!#:u+U!~,&!s5,fJ!#>M&!#<;$!#<X$!#<u$!#=:$!s+$;p!#=c,p!#=X,p!#=M,p!#=B,p!#=7,!|nH4MQ4NQ4PQ4QQ4RQ4SQ4TQ!z9%!yn%!y6~!y6+!#DYE2hQ4]!x&+cO7!y3+4c!#CbT!#tb$K!#Z[%f!#6k&d!#C\;8!x%,!x5~!x58O4Q1OQ3bQ3y!s/$\Q3a!xI}!xFY4Y!wU,Y!wUCS4!~V%4!vx%!|S%f!wA/S4gf0!#<8%UO1f[O2p!|;~!|;5!#9k$_!#PM-!s4$!#Nf%`!#6<+h!#P:53_!#Qk@`!#Qk2!#;B@5!tU/4O!#SG2Q!#SG@R!tZAS!#SG=!#9f$!#SG1PO!#SG8QO!#SGFR!#SGMR!#;^$i!#SG@Q!#;[-!sR+!#SD5R!#f3FS!#;l8!|634hf@Q31O1!#5c$!s%%Q1!%9j41PcS4jQ2\g01QCS4kg01QoS4l!sD%RXS4m!s1%SAS4n!#Qx%3]O1O2g01SjS4o!sF%TSS4pQ!s%1g01U2S4qO1O1S4rO1S4sO1S4tO1S4u!u9$3Q!t:$Q!sm$Q4sO2S4v!s:1rO2S4w!s:'m!s+$!tX%vO2S4x!sN'pQ!t8$2S4yO3!sO'!sD+qO2S4zO3S4{O3!s$%g01UQS4|O2!#3Y&O3!#dX,V=S4}!sb$!s+4!#r7%f6Q!#dz$5O2S4~O4S50f2!sD'O4f6!s\0!sR%4O2S51f6!sM-3!s2,O4f1!t34!tI?6O2S52!t:$!sk+S53O4O4!#5lB!#:r@!#ei$sQ2!#jC$54Q3BQ!#@N&Q4\Q2HO1O3S55!#;=%!#6a'!#B[n!#Y'$vO2S56Q3B!te'!#}]$s!#}c,57O1S58!yk$!#<u%59Q!#hg98O6S5:O7S5;!u+}2MO2S5<!u+-sQ1sQ!tw%=!tw0>!tw;9O6S5?!vzzg!ti,57O2S5@!x8+!t\9:O6S5A!t\E!#G6AV[S5B!s1%W>S5C!tO$6Q!s:$!vI'tO2S5DQ3AO3O3Q5@!#^m$!sR,!s/%4!y7'wO2S5E!~5$!zKI!v8F5D!sr3!#D3F!|/-3^O1!t_+O8!s$,!#?f@i3A4__x2pB013Ai3B4__x3!s4$Bi3C4__x4!s4$Ci3D4__x5!s4$Di3E4__x6!s4$E!#E'$i3F4__p!sr%Fi3G4__p!sr%G!#8g=Q1pf3!#^b%!#T,$vf6O2f7!s7+2M!s7$9O2S5F!#TR'f5O2S5Gf;O!#;K$!$B<,5f4O2O2f6O!$>^,7!$=x+!sf%6O2S5HQ1|f6!#?n0!s+A!#G5%3A!s+$B!s+$C!s+$D!s+$E!#GS$!s2$F!s+$G!#G_%Bp+01X!#Y{%!uO$N!s8'!#nq$p!#<h%!sJ+!s5,!sQ,!#b6$!s0$!sw,A!s0+@!s0&fCfIfLfXfYf]O?p!#eE%H!#cD%!#Df$Hp!#Dr{i3I!t9&!#e[$I!s+$H!#I7%eQ3x!s/$cQ3d!#I7}4_Q!#Q4$!wD'U!#^A&5I!s8,fUO3S5Jp!#Q:~!#Q:~!#Q:]V!#PISS5K!t=&3WQ!#P46S5L!#P7'!w%+O2!w53Mp!#P:~!#P:+hQ3w!s/$fQ3g!#U]~!#U]p!#>2FT!#Zf25N!#[u$5O!xE,^!#UhQQ1pQ2Tf0O2f1O2S5PQ!#Zs6!$#}%U!|b+~O2!s5,fCO3S5QpB!#Zs~!#Zs~!#Zs~!#Zs93BQ2i!x7+RO7S5S!#Zv`pf0!$2j%S5TQ!#Zo<!#nZ'!#Zo%!x41Up!}^~!}^-kQ3v!s/$iQ3j!#8a~eQ!#YH$D!u]'S!#YH~!#YH$S5V!zk~!#B774jQ2\Q4k!#R&6~O2!#Qa&uO2S5W!#Ry+!#RZ'yQ4zO3S5XO3S5YO3Q!#Qr0S5Z!{}+!#QpB5Q51O4S5[f5!#QT/3O2S5\!#Q{-O4f5!#Qb,!#QT25!t,:4~!s_1S5]!#QJl!#O`%!$I}'5^O1S5_!#Q_$`Q3BQ!#QL'S5a!#MSY!#PM<7O6O7S5b!t#[>Q!#Q3$c!#Kl_!#MF%A!#O%&=O2S5d!#M?-2iQ5`O3S5e!#M+md!sr34c!#LHJ!#L@$!#L8$!#L0$!#L$$!#6#%B013F!#KY9pf2Q2XO2S5f!#KY+5!#Jn$S5g!#K\+5O2f8O2S5h!#KH$f3f4!#K9%~!#Ke$iO2Q5GQ1|f5!$J$-5j!#K#\!#Jy&!#7c%N!#<q&2OO2S5k!#Jd+!#Fj+l!s8-!sW,!$<5$!s0$E!s0+!#5l'AfFfIfOfRO<p!#8P~!#8P+nQ3u!s/$lQ3m!#C0~!#C0~!#C01!#Z1%!#C$&Q3!#YV-!#m5D!#Bz6M!#Bz&Q!#m?0!#=i'5k!xS,fI!#vZ~!#vZ~!#vZ`E!#AqZ3G!#A`>M!vx,O2!w+~!w+6!|3&qQ3t!s/$oQ3p!|3~!|3~!|356!|3s1v!|3D!#5j,fF!|3~!|3~!|3%Q5KQ!#Sy'v!uL,!#\,'!uX~!uX/!z_&rQ3s!#Zp~!#Zp+!$:h$UO!$:h$!s5,fBO3S5mpB!#Q4~!#Q4~!#Q4~!#Q4<5<!#FD'nO7S5o!#Q4d!$iK$S5pQ!$+}@V!zq-!x41qp!zt~!zt%!s$1!{&$}Q4L!s/${Q3|!xV~!xV[!#Z~,5N!wbP5P!#Z~%1O!$N55Q!#ZR~!#ZR~!#ZR_!#Y^,5R!vlQT!$_a$1~!vl9!#Y2~!#Y2,41Q4K!zn$~Q40!w$~!w$[!$?e,!#=eJS5!$g=&4`!#=Z7S5sQ!#83~!#83~!#83_!#7?,5n!zmQp!$gP%M!zm9!#6k~!#6k%!zm$4Q4J!s/$2Q43!#AO~rQ5sQ!#r7~!#r7~!#r7j3U!#LoPW!#5&%z!y;9!#qn~!#qn,47Q4I!s/$5Q46!y;~!y;$!$K#$!$WW$UO!$WW$!s5,fT!#J>~!#J>6!uL-!ud/!uXKr!uX$z!#D|~!#D|?!$,r11y!$,r,S5t!#OD,5t!#E1T2>!$K0'0!zb7!#yt+C!#E-+!x;~!x;5!{%&8Q4H!#o0~!#o0&A!uQ'Z!#o0~!#o0$!uO$9Q4G!#o6~!$2J=!#o?2g01WaS5u!s1%XJS5v!z7$SQ1!%@@$!#oC:!$B8%Q!$B18!#o:C7Q52O4f7!#nl,2!#nx=3!sq1~f7!#oj%7O2O4f4!#oi-!#nwh!$?S%2S5wg01XkS5x!#kp%!sG+!$Ad$Q5EO3S5yO!$AP_59Q!$>:]5>Q!$=BF!$>xb2GO2S5z!$>xA;O6!#n|a!#p<$!$>k2A!#sZ,!wa&{O3S5|O3Q5z!$>s2y!$>]4!tBA|!sf$w!$=Y3!#p5\3Ei3J4__x7!s4$J!#71%!#pI$!$=,D?!%Ar$f2Q1rf4!%Ab%!#`/+7!#pK$!#iM+7O2f:!s7%5Hf<!$=,44f5O2!$=p&!$=,&8!$=,0qf5!$><&!#pq=!#pwG!$<x$3J!#9L$p!$<~05IQ5kQ!#ph:H!s0+!$9++J!s0+!$Z&&!#7`,DfFfIfUfV!$<Y&p!#7h~Q3iQ4FQ5VQ1OQ4<Q4E!s/$:Q4;!#:N~!#:N&!#st&fRO!$\z~!$\z5!#:Et!{Y3!$%M?!$%8,5\!$$?-O4S5}!$%1U2!$%13!#95F!$$4D!$#UD!$#6h!#:$&5^!#5f$~Q3A!#5_%!$#,n~!$#,~!$#,:5fQ5gQ!#~Y'4f3O2Q!#~O$!#~<h!#4-=!#}p+!#}f&!}+-!#}p&S!#}p~!#}p-4=Q4D!}?~!}?8!#DX3Q5u!s+$!#DN'!#<r$60!$4y&tO2O3Q!$4Z5!~02!#C?$2O2S61f!~E150!$^@'51!$^i16Q!$^$H!$[,D!|hA{Q!#Cp'2i!|q-_O1O2O3S6!$Zi'63!#BOv!$\4/5Q!$\+064!#DUG!$3RO8O2S65!#3=$!uS+!#3=e65!#B_O!#pT%{!ua+6!#Bbh!#3pD1?Q5g!#BK,Q1~f4!{3%F!$3_'5!$3_'6O2O2Q5HQ1p!#Ac$!#A_h!#4HR!$3:'!%/o$!#4\/fFfG!$3D%=p!#R0~!#R0&@Q4C!s/$>Q4?!#\\~!#\\&!%2h&!um$!%cv%!s6&!#FJ$!${]'M!$18~!$18~!$18%!$E5G!#7B$60Q4vO3Q5X!#7&B!#6x,5}f5Q!$C7H!#@eD!#5i[64Q5:!#R^\!#}8G!#53'!t6-!#3l+!#@VeB!#O:@!#Nx&4O2!#3U$!#3x/3!#3x$hQ11f:!$ek$5i!#NV%!#Ny$!#A+d!s+$G!#`o+!%+v,!#3zF!#3p,F!#3p0M!#AB~!#AB/AQ4B!#3g~!#3g,G!#6V3O2!s<,fK!$=q~!$=q~!$=q,!#iO5!#3#,!#B]'!#iaZ!#[g84O6Q66!};2!}5K!#iB+?Q11f!|+$0f!#8C%pf1f2!#iJ4!{}%!#iP-G!x?-!#IY+!xI-4p!{5~!{5%!s$9Q11Q1<p!%F&&=!s0&O2ei3K4LB1!%Sp$Ki3L4WS!s4&Li3M2LV!s2$Mi3N2WR!s2$Ni3O3PBZ!s3$Oi3P2LB!s2$Pi3Q2H!s2%Qi3R2W!sJ%Ri3S2WS!s2$Si3T2W!sJ%Ti3U2ST!s2$Ui3V2IN!s2$!tA%Vi3W2HW!s2$!s+&i3X2SL!s2$X!s+/i3Y2L!%TX$Yi3Z2S!s2%Zi3[2B!t:%[i3\2B!t$%\i3]3POP!s3$]!s+5i3^2PO!s2$^i3_2P!su%_!te%!t_-!tM%Y!t;%!t5%!t/%!st-^!sb%i3`4Epbs!z2$`i3a3Ew!s3%a!&xt$n20010!s#$12!s/&i3b1H!sK$bi3c3Elb!s3$c!sX=!sS'd3Ein!s3$d!sSEe3Ehw!s3$e!sSEf3Ela!s3$f!sSEg3Es!u\%g!sS+1!sS;h3Eb!uW%h!sSEi3Ebv!s3$i!sSEj3Epo!s3$j!sSEk2Ep!s2$k!sR=i3l1E!xG$!'2$$!%7P$1!v/Em2s1!s2$mo").
Qed.

(** ... and at DIG: the status from deflateStateCheck, the bits from DIG's own conjuncts *)
Lemma scal_DIG : forall s, DIG s -> ZdRepU.dsk_ranges s /\ ZdDeflPostU.dinv_m s.
Proof.
  intros s (D & B & BB & _).
  destruct (scal_DI (hn s) D) as (R & M).
  pose proof (hn_keep s) as (Ep & Epo & Ewr & Ess & Ewb & Ehb & Elv & Epbs & Ela & Ewz & Ehw & Ein & _).
  assert (ST : 0 <= ds_status s < 2^31).
  { apply st_range_chk. rewrite <- check_hn. exact (cf_check _ (proj1 D)). }
  unfold ZdRepU.dsk_ranges, ZdDeflPostU.dinv_m in *.
  rewrite ?Ep, ?Epo, ?Ewr, ?Ess, ?Ewb, ?Ehb, ?Elv, ?Epbs, ?Ela, ?Ewz, ?Ehw, ?Ein in R.
  rewrite ?Ep, ?Epo, ?Ewr, ?Ess, ?Ewb, ?Ehb, ?Elv, ?Epbs, ?Ela, ?Ewz, ?Ehw, ?Ein in M.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; lia.
Qed.

(** the twin's scalars are the model state's (DREL's dcoreq) *)
Lemma scal_twin : forall s1 X, DREL s1 X -> ZdRepU.dsk_ranges s1 -> ZdDeflPostU.dinv_m s1 ->
  ZdRepU.dsk_ranges X /\ ZdDeflPostU.dinv_m X.
Proof.
  intros s1 X DR R M. unfold ZdRepU.dsk_ranges, ZdDeflPostU.dinv_m in *.
  pose proof DR as (CORE & _). unfold dcoreq in CORE. injection CORE; intros.
  repeat match goal with H : ?a = _ |- _ => match a with context [X] => (try rewrite H); clear H end end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; lia.
Qed.

(** byte cells in DREL's regions at DI (F0a's model_bytes0) *)
Lemma mbytes_DI : forall s1, DI s1 ->
  (forall i, 0 <= i < ds_high_water s1 -> 0 <= arr_get (ds_window s1) i < 256)
  /\ (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256)
  /\ (forall i, ds_lit_bufsize s1 <= i < ds_lit_bufsize s1 + ds_sym_next s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256).
Proof.
  intros s1 [C I].
  assert (E : ds_window (zin s1) = ds_window s1 /\ ds_pending_buf (zin s1) = ds_pending_buf s1
              /\ ds_high_water (zin s1) = ds_high_water s1 /\ ds_pending_out (zin s1) = ds_pending_out s1
              /\ ds_pending (zin s1) = ds_pending s1 /\ ds_bi_valid (zin s1) = ds_bi_valid s1
              /\ ds_lit_bufsize (zin s1) = ds_lit_bufsize s1 /\ ds_sym_next (zin s1) = ds_sym_next s1
              /\ ds_sym_end (zin s1) = ds_sym_end s1 /\ ds_w_size (zin s1) = ds_w_size s1)
    by (destruct s1; repeat split).
  destruct E as (Ew & Ep & Eh & Epo & Epn & Ebv & Elb & Esn & Ese & Ews).
  pose proof (di_cty _ _ _ _ I) as CT. pose proof (ct_win _ CT) as UW. pose proof (ct_pb _ CT) as UP.
  pose proof (di_hw _ _ _ _ I) as HW. pose proof (di_pop _ _ _ _ I) as POP. pose proof (di_bv _ _ _ _ I) as BV.
  pose proof (di_pout _ _ _ _ I) as PO. pose proof (di_pend _ _ _ _ I) as P0. pose proof (di_room _ _ _ _ I) as RM.
  destruct (di_syms _ _ _ _ I) as (syms & SY & _). pose proof (sy_next _ _ SY) as SN.
  rewrite Ew in UW. rewrite Ep in UP. rewrite Eh, Ews in HW. rewrite Epo, Epn, Ebv, Elb in POP. rewrite Ebv in BV.
  rewrite Epo in PO. rewrite Epn in P0. rewrite Esn, Ese in RM. rewrite Esn in SN.
  pose proof (cf_wl _ C) as WL. pose proof (cf_bl _ C) as BL. pose proof (cf_symend _ C) as SE.
  pose proof (cf_lbs _ C) as LB. pose proof (cf_hbits _ C) as HB.
  assert (LB0 : 0 < ds_lit_bufsize s1) by (rewrite LB; apply Z.pow_pos_nonneg; lia).
  split; [intros i Hi; apply UW; lia|].
  split; [intros i Hi; apply UP; lia| intros i Hi; apply UP; lia].
Qed.

Lemma mbytes_DIG : forall s, DIG s ->
  (forall i, 0 <= i < ds_high_water s -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, ds_pending_out s <= i < ds_pending_out s + ds_pending s -> 0 <= arr_get (ds_pending_buf s) i < 256)
  /\ (forall i, ds_lit_bufsize s <= i < ds_lit_bufsize s + ds_sym_next s -> 0 <= arr_get (ds_pending_buf s) i < 256).
Proof.
  intros s (D & _). pose proof (mbytes_DI (hn s) D) as X.
  pose proof (hn_keep s) as (Ep & Epo & _ & _ & _ & _ & _ & _ & _ & _ & Ehw & _ & _ & _ & _ & _ & _ & _ & Esn & Elb & _
                             & Ewin & Epb).
  rewrite Ehw, Ewin, Epo, Ep, Epb, Elb, Esn in X. exact X.
Qed.

(** ranges4 / legal / sym of a DIG state outside INIT_STATE (F0a's post_m0 at r16's dsk_legal) *)
Lemma post_DIG : forall s1, DIG s1 -> ds_status s1 <> INIT_STATE ->
  ZdRepU.dsk_ranges4 s1 /\ ZdRepU.dsk_legal s1 /\ ZdRepU.dsk_sym s1.
Proof.
  intros s1 Hd NI. destruct Hd as (D & B & BB & HH & GZ). pose proof D as (C & I).
  assert (E : ds_matches (zin (hn s1)) = ds_matches (hn s1) /\ ds_last_flush (zin (hn s1)) = ds_last_flush (hn s1)
              /\ ds_match_available (zin (hn s1)) = ds_match_available (hn s1)
              /\ ds_sym_next (zin (hn s1)) = ds_sym_next (hn s1) /\ ds_sym_end (zin (hn s1)) = ds_sym_end (hn s1))
    by (destruct (hn s1); repeat split).
  destruct E as (Em & Elf & Ema & Esn & Ese).
  pose proof (di_matches _ _ _ _ I) as M. pose proof (di_lf _ _ _ _ I) as LF. pose proof (di_ma _ _ _ _ I) as MA.
  pose proof (di_room _ _ _ _ I) as RM.
  destruct (di_syms _ _ _ _ I) as (syms & SY & _). pose proof (sy_next _ _ SY) as SN.
  rewrite Em in M. rewrite Elf in LF. rewrite Ema in MA. rewrite Esn, Ese in RM. rewrite Esn in SN.
  pose proof (cf_strategy _ C) as ST. pose proof (cf_table _ C) as TB.
  pose proof (cf_symend _ C) as SE. pose proof (cf_pbs _ C) as PB.
  unfold cfg_ok, cfg_okt in TB. destruct TB as (_ & _ & TN & _).
  pose proof (df_bs _ (DI_dwf _ D)) as BS.
  pose proof (hn_keep s1) as (_ & _ & _ & _ & _ & _ & _ & Epbs & _ & _ & _ & _ & Est & Elf' & Enm & Ema' & Emt & Ebs & Esn'
                              & Elb & Ese' & _ & _).
  rewrite Emt in M. rewrite Elf' in LF. rewrite Ema' in MA. rewrite Esn', Ese' in RM. rewrite Esn' in SN.
  rewrite Est in ST. rewrite Enm in TN. rewrite Ese', Elb in SE. rewrite Epbs, Elb in PB. rewrite Ebs in BS.
  assert (CK : deflateStateCheck s1 = false) by (rewrite <- check_hn; exact (cf_check _ C)).
  unfold ZdRepU.dsk_ranges4, ZdRepU.dsk_legal, ZdRepU.dsk_sym.
  split; [repeat split; destruct MA as [MA|MA]; lia|].
  split.
  - split; [exact CK|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros [X|[X|X]]; [exact (False_ind _ (NI X)) | exact (GZ X) |].
    apply (fun h => proj1 (HH h)). unfold hdr4.
    destruct X as [X|[X|[X|X]]]; rewrite X; reflexivity.
  - split; lia.
Qed.

(** the in-call record of a run state reads only the stream and wrap, which [hn] keeps *)
Lemma dcall_hn : forall IL OC T0 s, dcall IL OC T0 (hn s) -> dcall IL OC T0 s.
Proof.
  intros IL OC T0 s H. pose proof (hn_fields s) as (_ & _ & _ & Fm & Fw & _).
  destruct H; constructor; rewrite <- ?Fm, <- ?Fw; assumption.
Qed.

(** zpost_ok of a run state from its in-call record (as DeflInvCore.deflate_safeG) *)
Lemma zpost_DIGc : forall ws hs PBL zc t rc,
  DIGc ws hs PBL (zlength (zc_input zc)) (zc_avail_out zc) (zs_total_out (zc_strm zc)) t ->
  (rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR) ->
  RefDeflatePost.zpost_ok zc (ds_strm t) rc.
Proof.
  intros ws hs PBL zc t rc (D & _) RC.
  pose proof (dcall_hn _ _ _ t (co_call _ _ _ _ _ _ _ D)) as CL.
  destruct CL as [Eil _ Hni Hai Hin _ Hao Hout Hob _ Hto Hti Had Had1 Had2 Hdt].
  pose proof (wrap64_range (zs_total_out (zc_strm zc) + zlength (cs_out_rev (ds_strm t)))) as W64.
  unfold RefDeflatePost.zpost_ok. rewrite Hto. repeat split; try assumption; try lia.
  all: unfold Z_OK, Z_STREAM_END, Z_BUF_ERROR, Z_STREAM_ERROR in RC; lia.
Qed.

(** the twin's zpost_ok: the twin facts across the call give it the model's stream (DREL's dcoreq) and return code
    (zret_of_cs carries it) (F0a's twin_zpost0, any gzhead) *)
Lemma twin_zpost : forall gzh ds ds' zc f,
  RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f)))
                             (snd (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f)) ->
  snd (deflate_gm gzh ds zc f) = snd (deflate_gm gzh ds' zc f) ->
  ZdDeqU.DEQs (fst (deflate_gm gzh ds zc f)) (fst (deflate_gm gzh ds' zc f)) ->
  RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)))
                             (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)).
Proof.
  intros gzh ds ds' zc f ZP ER ED.
  unfold deflate_gm in ER, ED. cbv zeta in ER, ED.
  destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f) as [s1 rc].
  destruct (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f) as [X rcv].
  cbn [fst snd] in ER, ED, ZP |- *.
  unfold zret_of_cs in ER. injection ER as _ _ _ ERC. subst rcv.
  destruct ED as (DR & _). pose proof DR as (CORE & _). unfold dcoreq in CORE. injection CORE; intros.
  repeat match goal with H : ds_strm X = _ |- _ => rewrite H; clear H end.
  exact ZP.
Qed.

(** the model result is the run state's deflate_core_g *)
Lemma gm_fstG : forall gzh s zc f, fst (deflate_gm gzh s zc f) = fst (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) f).
Proof. intros gzh s zc f. unfold deflate_gm. cbv zeta. destruct (deflate_core_g gzh _ f); reflexivity. Qed.

(** ZdHdrpU's call-entry counter ranges from DIGc *)
Lemma HIN_DIGc : forall ws hs PBL ILEN OCAP tot0 s, 512 <= PBL -> DIGc ws hs PBL ILEN OCAP tot0 s -> ZdHdrpU.HIN s.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s HP (D & B & _).
  pose proof (dcore_basics _ _ _ _ _ _ HP _ D) as (_ & qPB & qPbs & _ & qPp & qPo & qPop & qBv & _ & _ & _ & _ & _ & qAo & _).
  pose proof (hn_fields s) as (Fp & Fo & _ & Fm & _ & Fz).
  rewrite Fp in qPp. rewrite Fo in qPo. rewrite Fp, Fo in qPop. rewrite Fz in qPbs. rewrite Fm in qAo.
  unfold ZdHdrpU.HIN. split; [exact B|]. split; [exact qPp|]. split; [lia|]. split; [exact qAo | lia].
Qed.

(** a run state with FG's wrap premise is not at INIT_STATE (DI's di_initw) *)
Lemma ni_DIGc : forall ws hs PBL ILEN OCAP tot0 s, DIGc ws hs PBL ILEN OCAP tot0 s ->
  (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> ds_status s <> INIT_STATE.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s (D & _) W X.
  assert (S2 : ds_status (hn s) = INIT_STATE) by (rewrite hn_status, X; reflexivity).
  pose proof (di_initw _ _ _ _ (co_inv _ _ _ _ _ _ _ D) S2) as Y.
  pose proof (hn_fields s) as (_ & _ & _ & _ & Fw & _). rewrite Fw in Y.
  rewrite (W ltac:(rewrite X; discriminate)) in Y. lia.
Qed.

(* ===================================================================== *)
(** ** INIT_STATE is never entered by a call that starts outside it *)
(* ===================================================================== *)

Create HintDb fghk.
#[local] Hint Rewrite hpk_flush_pending hpk_tr_align hpk_tr_stored_block hpk_clear_hash ZdHdrpU.hpk_slf ZdHdrpU.hpk_sss
  ZdHdrpU.hpk_sbs ZdHdrpU.hpk_sins : fghk.

(** the compressor and what follows it keep the status, or set FINISH_STATE (ZdHdrpU.blocks_body_st, any predicate) *)
Lemma blocks_body_P : forall (P : Z -> Prop) t flush, P FINISH_STATE -> P (ds_status t) ->
  P (ds_status (fst (blocks_body t flush))).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflResGU ()) [] "#$0Rp%1p%2p'2g00<aS10p-0pB1000g0000S11Q10f2g01YRS12O1f3g00gPS13f2O1O1g01[0f3f2O!si$GS14g01\US15Q!s%&0Q10O2!s',S16g01]5S17g01^HS18Q11g01^eS19g01`AS1:!sz%O3O1Q17f3O1O3Q1:f4f3O2!s}$1Q19!s1-Q14Q16Q17Q!su$Q19f0!sd'6O1O3f8Q13!sC%g00OdS1;Q10O1!sh-!s/%!s=%O2S1<f1g01EoS1=Q1<g01a_S1>g01b<S1?f0g01cZS1@O2Q!s5&e6S1AO2S1BO2g01fRS1C!s{-Q1=!ua%g2S1Dg01gOS1Eg01hmS1F!sD%Q1>Q1B!sw'jFS1GO!v|$1kbS1Hf1Q12O2f1n010!s#$2!wp%I!wU%07SS1J!sV$m>S1KQ1Ig017BS1Lg006nS1MO1O2Q1I!sg1g01n^Q10g01o@O2S1NO4!t_$<!tY&20PS1OO2!s;'DQ1EQ1Fg021lS1P!u3'Df8g023HS1QO2g024cS1RQ1I!us,266S1S!sP'6TS1TO2!sE'!s='7gS1U!t;&1Q1Dg00DPS1Vg029?S1Wg02:XS1X!uU%M]S1Y!w$&JQ1JO4S1ZO1S1[!s8$!tW$<2S1\g02=NS1]g02>oS1^Q1[!sF$!s'/[!v71Q1Z!s7-100!vY1100!sV01O1S1_O1!tG&Q!xn2KQ1_Q1LQ!wL'!w+$!sI1_Q!uB&O4!t601!sO3I!sO:0!s]1i201xi211si226bstaten20011!uV$121!s%$!|z$O1i232HApB1123f0!|j;!tY'9f1f0O4!|w'9!}]%>Q1?f1Q!{p%`!s3&!{+$S1a!xA$=f=!}D$=Q11f0Q1Hf4!{=%4i241bn01124!wH'O1O1f0f9g01;kS1bQ10Q13f;O1Q10f=f0O1i251zpB0125!~F$f3O1g02@MS1cf3f;f1O3O6!s}1pB2124f;!tW+Q1aQ1Hf2!tX$S1df2!tV5!}Z-?f2!uY$!s0&!uV$Q1Hf3!u@%3!sc1!s\$1!vh+f!x0$7f1O1O3S1eQ!uM+!{q$0f@f0O1!uH&3Q13f!tK$cf1f2f0O3O6i262Hy!sH$6i271!s1%7!t3$ef?!sY&O1!#7u$!x?$7f0!x0'!#4>,<!uD&4Q!#4x&4!uN$O2S1fQ!#4n5!~Z+!t/%!{N&Kf1!{?,!#4M2Q!#3U04Q!#3P5Q!#3K-<Q1QO2Q1Rf!w;-S!s@&!#361<Q!#31/Q1VQ1WQ1Xf1Q!~t4gO1S1h!u'+\Q1]Q1^Q1h!~e4h!u83g!s71!uY3!~d5i!~d?i!~dBi!~dI!uZ,!~c>00!y{$jQ1f!}4%!~/4!x}/f0!xcA3!xc03!u>,S1k!{\$!v3-!xf26!xfD>!xf+3!xf2>!xf4>!xf;3!xf5lO1S1m!xf5m!xf4m!u83l!xf23!xfCn!v?+S1o!xi6n!xiBn!xi;S1p!xl2!u`+O4S1q!xoAO!#B$+f0!x=,2!t|-r!y5B!y,5f0Q1Kf4!~X-4!xp6!tK'4!tK'b!#5\%!s>$6!t>%f0!sI+i281ppB0128g00S[S1s!sW,O2S1t!tk$kO1g02AUS1u!zF/O6!u7Jk!tk0!v8$eQ1t!sdHf3!sc6!#8A,1!#9W&!vkNQ1rQ1Kf2!vl-2!vl>2!u#&?f5!|f$S1v!~=J!}6=?!}6$S1wQ1Rf4O!}91?!}94?!}9;4!}95xO1S1yO!}94y!}94y!uk3x!}924!}9Cz!#6y>z!}62S1{!sL3z!|f/|!}<1!xv24!#7#:!{[4o!wdJ!u#4!wf-@!#5v'5!wc2@!wc&S1}!sU0!wf95!wf5~O1S20!wf420!wf320!wf3~!wf25!s61S21!wi422!#5\@22!#5\:!vv'5!vv'w!vvB!vn;f0Q1Rf6!vf2A!{K4A!vc$S23!vf66!vf424O1S25!vf55!vf4!vE2Q2!{>2S26f6!{QB27!vf2!#RS0!#6j+!um$!yM$O1S28O1S29!#6z1!sY$!#6u$S2:!s`-!s]+;Q!s>-!zA$2:Q!#7C'5!tS$2;g02B_!s4$6Q29g02D;S2<!sm+O6S2=!s~$KQ28!#>~,2>O1Q1u!s;0!#7sJ2>!ut05!#5r%}!y2^!xn'B!|S;7!xk5?O1S2@!xk&S2A!xn-@!xn4@!x]3BQ2?!|Y27!s61O1S2C!x`:7!x`&!zg&!uk`!u[,8!u[5DO1S2E!{H5E!ul&F!s-&G!s-&HQ2E!{Q3D!uN5I!uN:8!uN'A!uN^!#9e'!uK$9!uK3O1S2J!wg4J!ts5K!ts:9!|}62HO1S2LO1S2M!|y29!|y/N!s\,!sY%OQ!s:0GO1S2P!s:1FO1S2Q!s:1EO1S2R!s:1!wr$S!s:/f8O1!s6$s!s6,O2Q2Sg02E\S2T!xa5O6Q2Rg02G?!sw$O6S2UQ2Qg02H]!xe'O6Q2Pg02IgQ!xo&O6Q2Og02K1Q!xy&O6Q2MQ2<!u]$O6S2V!~e'L!~e/WO!~e%L!~eVW!yQ5e!w[1!vD$XO1S2Y!v5,!vU%2UQ2Y!tn$E!tn%Z!tn'X!tn/[!tn&X!tnV[!tn6!#De%1!#:~$!#DeO!{K$2BO1S2\!~u?!uz2?O1S2]O1S2^!zW28!zW/_!y_-!sY$`Q!s:-f7O1!s6$s!s6,O2Q2`Q2T!#5r4O6Q2^!vz$?!vz%a!vz']!vz/b!vz&]!vzVb!un6!vzd6O1S2c!#<S>!vz0!s9$1S2d!vv27!vv/!sX,f6O1Q2e!vb,6!vb%dQ2<!s2$6S2f!vG&!t'%!vK/g!vK%!s?3!vOLg!uC6!vOd!uu$h!vO:5!t2U{!#Go/e!#CvQ2!zG+!#AQ42!sjK8!sj5!#?GW2C!so5!#=LX2I!sp5!#;nX2K!sp5!#:k&2V!sjJL!t\:eQ2Z!siJX!si;!zO]2\!w5:eQ2a!siJ]!si;!te^c!zQ:eQ2f!|yJ!~P&!sm9!ti^h!{P;!szP|!}i1!sbPp!sb'!#Z-Dq!sQ1!t50!#YtB!#XQ$v!s/'!#XZ6=!#Sr'!#Ou,S!s@&!#P21=!#JB:2!#Ge4iO1S2jO!#Ge3j!#EV3j!#G\2i!#J<12!#P+Bk!#XW=2k!#7K1!x{3k!x{,!#T10!sO1f!#TY:!#XQ'2!xuG!v0$!#ox%eO2i291K!sK$9!s+$0i2:2NX!s2$:!#ql%!xA7!#t'&@O2Q1`!un5!wh+!x^%!s5%aQ!#rM%!vk-S2l!#i`-Q2l!vM-2!#g<1!v^&!#i_&1!#i_C9!ys'Q2l!yt29!yt49!yt:!tb$!yu3mO1S2n!yu5n!yu4n!yu3m!x,1!u\1!#{062o!yv?o!yvBo!yvI!u\-!#{0@O3O1O1epB0123i2;2bs!s2$;i2<1a!s1$<f1f0O2i2=1d!#{K%801!#{K$=124f1O!zX%8!s+$3f4!z#4g02L<!$,u+O1ei2>1N!t,$>i2?2PF!s2$?i2@5flush!s5$@i2A1t!s1$Ai2B1P!s1$Bo").
Qed.

Lemma tail_ni : forall t f, ds_status t <> INIT_STATE -> ds_status (fst (core_tail t f)) <> INIT_STATE.
Proof.
  intros t f N. unfold core_tail.
  destruct (negb (f =? Z_FINISH)); [exact N |]. destruct (ds_wrap t <=? 0); [exact N |].
  rewrite ZdHdrpU.st_trailer. exact N.
Qed.

Section NI.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).
  Local Notation HRH := (HRH ws hs PBL ILEN OCAP tot0).

  Lemma HRH_ni : forall r, HRH r -> ds_status (fst r) <> INIT_STATE.
  Proof.
    intros [t o] (_ & _ & _ & _ & _ & _ & R). cbn [fst].
    destruct o as [rc|].
    - destruct R as (_ & _ & [H | H]).
      + intros E. unfold hdr4 in H. rewrite E in H. discriminate H.
      + rewrite H. discriminate.
    - destruct R as (H & _). rewrite H. discriminate.
  Qed.

  (** the header pass (as ZdDeflInvG9U.DIGc_f3g) *)
  Lemma f3g_ni : forall gzh s, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_pending s = 0 -> ds_pending_out s = 0 -> ds_status s <> FINISH_STATE -> ds_gzhead s <> 0 ->
    ds_wrap s = 2 -> ds_status (fst (ZdDeqEarlyU.f3g_spec gzh s)) <> INIT_STATE.
  Proof.
    intros gzh s BY Hs P0 Po0 NF G W. pose proof Hs as (D & B & BB & HH & GZ).
    destruct (status_cases s (DIGc_check ws hs PBL ILEN OCAP tot0 s Hs)) as [St | [St | [St | [St | St]]]].
    - exfalso. exact (ni_DIGc ws hs PBL ILEN OCAP tot0 s Hs (fun _ => W) St).
    - rewrite (f3g_gz gzh s St).
      assert (S2 : ds_status (hn s) = GZIP_STATE) by (rewrite hn_status, St; reflexivity).
      pose proof (hn_fields s) as (_ & _ & Fs & _).
      destruct (di_init _ _ _ _ (co_inv _ _ _ _ _ _ _ D) (or_intror S2)) as (_ & _ & SN). rewrite Fs in SN.
      destruct (gzip_g_HI ws hs PBL ILEN OCAP tot0 HPBL gzh s G St D P0 Po0 SN ltac:(split; [lia | exact (GZ St)]) BB)
        as (R1 & R2 & R3 & R4).
      destruct (deflate_gzip_header_g gzh s) as [t o]. cbn [fst snd] in *. subst o. cbv iota beta.
      apply HRH_ni. exact (from_extra_HRH ws hs PBL ILEN OCAP tot0 HPBL gzh t BY R2 R3).
    - unfold ZdDeqEarlyU.f3g_spec.
      assert (NI : (ds_status s =? INIT_STATE) = false)
        by (apply Z.eqb_neq; intros E; rewrite E in St; discriminate).
      assert (NG : (ds_status s =? GZIP_STATE) = false)
        by (apply Z.eqb_neq; intros E; rewrite E in St; discriminate).
      rewrite NI. cbn [andb]. cbv iota beta zeta. rewrite NI. cbv iota beta zeta. rewrite NG. cbv iota beta zeta.
      apply HRH_ni. apply from_extra_HRH; [exact HPBL | exact BY | exact (DIGc_HI ws hs PBL ILEN OCAP tot0 s Hs St) | exact Po0].
    - rewrite (ZdDeqEarlyU.f3g_other gzh s) by (rewrite St; discriminate).
      cbn [fst]. rewrite St. discriminate.
    - exfalso. exact (NF St).
  Qed.

  (** a front return (as ZdDeflInvG10U.DIGc_front) *)
  Lemma front_ni : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> ds_status s <> INIT_STATE ->
    match ZdDeqEarlyU.front_spec_g gzh s f with FrontRet a _ => ds_status a <> INIT_STATE | _ => True end.
  Proof.
    intros gzh s f BY Hs G W NI. unfold ZdDeqEarlyU.front_spec_g, f1_spec.
    pose proof (DIGc_check ws hs PBL ILEN OCAP tot0 s Hs) as CK. rewrite CK. cbn [orb].
    destruct (Z.ltb_spec Z_BLOCK f) as [F5 | F5]; cbn [orb]; [cbv beta iota; exact NI|].
    destruct (Z.ltb_spec f 0) as [F0 | F0]; cbn [orb]; [cbv beta iota; exact NI|].
    destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH)) eqn:FF.
    { unfold err_return. cbv beta iota. destruct s; exact NI. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s)) 0) as [A0 | A0].
    { unfold err_return. cbv beta iota. destruct s; exact NI. }
    unfold Z_BLOCK in F5.
    pose proof (DIGc_f2 ws hs PBL ILEN OCAP tot0 HPBL s f Hs ltac:(lia) A0) as R2.
    pose proof (f2_keep s f) as K2. cbv zeta in K2.
    destruct (f2_spec s f) as [a rc | a | a].
    - destruct K2 as (Ks & _). rewrite Ks. exact NI.
    - destruct R2 as (Ha & Pa & Poa & Na). destruct K2 as (Ks & Kw & Kg).
      pose proof (f3g_ni gzh a BY Ha Pa Poa Na ltac:(rewrite Kg; exact G)
                    ltac:(rewrite Kw; apply W; rewrite <- Ks; exact Na)) as R3.
      destruct (ZdDeqEarlyU.f3g_spec gzh a) as [t [rc|]]; cbn [fst] in R3.
      + exact R3.
      + unfold blocks_or_idle. destruct (blocks_cond t f); [exact I|].
        destruct (f =? Z_NO_FLUSH); [exact R3 | exact I].
    - unfold blocks_or_idle. destruct (blocks_cond a f); [exact I|]. destruct (f =? Z_NO_FLUSH); [| exact I].
      destruct K2 as (Ks & _). rewrite Ks. exact NI.
  Qed.

  (** the whole call *)
  Lemma core_g_ni : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    ds_status (fst (deflate_core_g gzh s f)) <> INIT_STATE.
  Proof.
    intros gzh s f BY Hs G W. rewrite ZdDeqEarlyU.deflate_core_g_front.
    pose proof (ni_DIGc ws hs PBL ILEN OCAP tot0 s Hs W) as NI.
    pose proof (front_ni gzh s f BY Hs G W NI) as R.
    pose proof (DIGc_front ws hs PBL ILEN OCAP tot0 HPBL gzh s f BY Hs G W) as R'.
    destruct (ZdDeqEarlyU.front_spec_g gzh s f) as [a rc | t | t]; cbn [FRG] in R'.
    - exact R.
    - destruct R' as (_ & St & _).
      pose proof (blocks_body_P (fun st => st <> INIT_STATE) t f ltac:(cbv beta; discriminate)
                    ltac:(cbv beta; rewrite St; discriminate)) as NB.
      destruct (blocks_body t f) as [s2 [rc|]]; cbn [fst] in NB |- *; [exact NB | apply tail_ni; exact NB].
    - destruct R' as (_ & St & _). apply tail_ni. rewrite St. discriminate.
  Qed.
End NI.
