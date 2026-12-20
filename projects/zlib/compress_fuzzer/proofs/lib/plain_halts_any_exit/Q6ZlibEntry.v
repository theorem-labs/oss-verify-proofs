(** * Q6ZlibEntry — the zlib header step: init at wb 15, one composite step.

    OWNER: q6-fixedtbl lane (zlib z-repro campaign, 2026-08-20; trilogy).
    Unlike gzip's concrete 10-byte header, the zlib header is TWO
    QUANTIFIED bytes (the face's core is header-validity-free), so the
    four header checks are DESTRUCTED rather than computed: each failure
    lands in M_BAD (absorbed), FDICT lands in M_DICTID (absorbed via
    Z_NEED_DICT — [zr_dictid_absorb]), and the pass lands at M_TYPE with
    flags 0, the adler-init check, and [dmax = 2^len] carried as an
    existential (len depends on b0's high nibble; nothing downstream
    reads dmax).

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits BwStream ZBitsIn Inflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ZRepro ZReproL0C.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Q6ZlibEntry () := KReplay.lz_vm "#$eYI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate4Strm00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4list00C!tjq4Base4zarr!tG25Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!uD?1!s`>t!s`@2!sD=8positive!sKI3!tR34Znat5Nat2Z9is_nonnegC!w=;6length!u?<6of_na!uC-!w}81I4!sf&9micromega:ZM!s1';!s{%!x=$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!zk=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!v{<8B!uI&C!yL@CZ!sT$Checker_soundK!}|72eq01!wr=bool00K!sFA1I!t$;0!ttA=!tt0C!z|<4find!#54q5Chunk4zlenC!u578eq_ind_r!~=<3add!~:B!x67;ZifyClasses;rew_iff_rev!sq<3nat!yj>!sE$1!t7B5mkrel!u_9!tN%fl!siB6mkapp!uHC3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!uj@0!}@E3!~2I1!#81;3appC8!z7b9ZReproL0C8zlen_app!#?,zMode!#>Gs!t+'6q_mode!v-n3zrq!sud;Q6ZlibEntry6zr_zi0K!v}~!yD4!|U%6!#36$!#5a8or!#CD3!#5{&x00!x{z5InfSt!t,|7!t,$ep!z,|8inf_HEAD!z/n5zr_ic!u#z9inf_FLAGS!v0~_TIME!~?{inf_OS!v=~_EXLEN!t/~_EXTRA!wF~_NA!wF|;inf_COMMENT!|c~_HCRC!t-z:inf_DICTID!u8~!t0$!|s~_TYPE!v@~!t-$DO!t0~_STORED!|x~_COPY_!wK~!t/$!u7~_TABL!~%~f_LENLEN!#6Nz<!vB%DE!t2~8!u=&!xV{7!t-&!{p~_LENEX!#34~_DIST!y^~!t-$!u9}!{r$MATCH!xS~_LI!u6~f_CHECK!y\~_LENGTH!y\~_DONE!wH~_BAD!t,~_MEM!v<~_SYNC!#O=y7!#L8&1!u7z6h!#S?$!t+y5s_hdr!t'z4q_st!#SU~0N!t+~e0:!~r{h_havedict!#Wgo9zr_zist_!w;~de0<!{P}wrap!#q3F!#r_<3eqb!|:{qmode!vy~e0=!#Yfy2NB!#`h|inf_nb!#3J|br!#e9;4andb!sD=negb!y@<4la!#m/s7ZBitsIn7br_hold!#;zzqset_br!t,~t_st!t,z9set_check!{Tz6IStat!#iB|7w_wbits!#=&|win!wC~!u4x8Checksum7crc32_z!wC{h!yR%!#yNA2!$&8<shiftr!~Xz;br_initbits!#8y~02!#s~<or!#5L<6modulo!v<Bl!v<z:br_bits_of!#8~{ba!#6ur;!t&&Fast@MSG_HEADER!#PFw4Base:Z_DEFLAT!#_ks!uA/BMSG_UNKNOWN_METHOD!#B5<ltb!|@~drop!#4Bu!ud/?MSG_WINDOW_SIZ!#om{qcheck!#7d~flag!#9rz8set_dmax!#8lz9adler32_z!#T?~tep02I!zny2BR0!#~cs!t&-1!#3Xv5zlist!~==sub!wVz2NB!#Nm=8eqb_spec!$0};7reflect!$8X3!$%U+1!$9T9x!s@:3a!$={$!su:2!|jz:zset_!{f$!$19zIHdr0!$-@z!#G}&1K!u4~!t+~Win!|k{zero!u-|Cu!{I0!$K\53!tJ|Tab!wX|6TblRef!wZztnon!#ZK{IBld!u-y4Z_OK!#[LzOB!~{|2OB01I!}q~!$9B{!|o%!t+}Tab!t+~Bld00!$Jc;tran!#Q=z!$=y%1C5!#4H'!#4@%6IntDef!#?=$!tj87f_equal!sb>!#Q?&!t+>add!t+83not!$=Nm<!#cg$_pull2!$XS?!$V7F5!$J5H!sM7!$Z8:2!syD5Psatz06!sOK4!$LM=3Pol!$WWE!sp&2!u>N1!v{@!$XKE4!#M+zinf_step".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** The wb-15 init state, explicit (= [ZReproL0C.zr_ist0], pinned by vm). *)
Definition zr_zi0 : IState :=
  {| s_hdr := {| h_mode := M_HEAD; h_last := 0; h_wrap := 5; h_havedict := 0;
                 h_flags := -1; h_dmax := 32768; h_check := 0;
                 h_total := 0; h_head := 0 |};
     s_win := {| w_wbits := 15; w_wsize := 0; w_whave := 0; w_wnext := 0;
                 w_alloc := false; w_win := zzero |};
     s_cur := {| u_length := 0; u_offset := 0; u_extra := 0;
                 u_back := -1; u_was := 0 |};
     s_tab := {| t_lencode := TRcodes 0; t_distcode := TRcodes 0;
                 t_lenbits := 0; t_distbits := 0; t_next := 0;
                 t_codes := tnone; t_sane := 1 |};
     s_bld := {| b_ncode := 0; b_nlen := 0; b_ndist := 0; b_have := 0;
                 b_lens := zzero; b_work := zzero |};
     s_hold := 0; s_bits := 0 |}.

Definition zr_zz0 : Strm :=
  {| z_tin := 0; z_tout := 0; z_adler := 1; z_dtype := 0; z_msg := 0 |}.

Lemma zr_init_15' :
  inflateInit2 z_fresh state_fresh 15 = Some (zr_zz0, zr_zi0).
Proof. vm_compute. reflexivity. Qed.

(** The post-HEAD zlib template: flags 0, adler-init check, dmax varies. *)
Definition zr_zist_t (m : Mode) (dm : Z) : IState :=
  {| s_hdr := {| h_mode := m; h_last := 0; h_wrap := 5; h_havedict := 0;
                 h_flags := 0; h_dmax := dm;
                 h_check := adler32_z 0 true [];
                 h_total := 0; h_head := 0 |};
     s_win := s_win zr_zi0; s_cur := s_cur zr_zi0; s_tab := s_tab zr_zi0;
     s_bld := s_bld zr_zi0; s_hold := 0; s_bits := 0 |}.

(* ==========================================================================
   1.  The two absorbers the non-pass arms hand to the assemblies.
   ========================================================================== *)

Lemma zr_bad_absorb : forall c q,
  h_mode (s_hdr (q_st q)) = M_BAD ->
  inf_loop 1 c q = Some (InfLeave (qset_ret q Z_DATA_ERROR)).
Proof.
  intros c q Hm. cbn [inf_loop].
  unfold inf_step, q_mode. rewrite Hm.
  unfold inf_BAD. reflexivity.
Qed.

Lemma zr_dictid_absorb : forall c q,
  h_mode (s_hdr (q_st q)) = M_DICTID ->
  h_havedict (s_hdr (q_st q)) = 0 ->
  (exists q2, inf_loop 1 c q = Some (InfLeave q2) /\ q_ret q2 = q_ret q)
  \/ (exists q2, inf_loop 1 c q = Some (InfRet q2 Z_NEED_DICT)).
Proof.
  intros c q Hm Hd. cbn [inf_loop].
  unfold inf_step, q_mode. rewrite Hm.
  unfold inf_DICTID.
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:EN.
  - right. unfold inf_DICT.
    match goal with |- context [h_havedict (s_hdr (q_st ?X))] =>
      replace (h_havedict (s_hdr (q_st X)))
        with (h_havedict (s_hdr (q_st q))) by reflexivity end.
    rewrite Hd.
    change (0 =? 0) with true. cbv beta iota.
    eexists. reflexivity.
  - left. eexists. split; [reflexivity | reflexivity].
Qed.

(* ==========================================================================
   2.  THE entry step.
   ========================================================================== *)

Lemma zr_zl_entry : forall z b0 b1 rest obuf put cap,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  (exists q', inf_step zr_ic (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap)
              = InfCont q'
      /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists q', inf_step zr_ic (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap)
              = InfCont q'
      /\ h_mode (s_hdr (q_st q')) = M_DICTID
      /\ h_havedict (s_hdr (q_st q')) = 0)
  \/ (exists z' dm,
        inf_step zr_ic (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap)
        = InfCont (zrq (zr_zist_t M_TYPE dm) z'
                       ([b0; b1] ++ rest) 2 obuf put cap)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Q6ZlibEntry ()) [] "#'[mp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g001NS11Q11g001lS12Q11O1g002LS13Q!sA'3eS14g004@S15g004\S16f5O2g005:S17f5g005VS18g0064S19Q!s%7g006YS1:O1O1S1;O1S1<O1S1=O1!s$%S1>O1S1?O2O2S1@Q1@g007>S1Ag007cS1BQ11f5O2S1CO1Q15Q16g008CS1DQ1CO1O2Q14!s>%f7O2Q17f7Q1?O2!s:%Q1DQ!sj%7O2O1O2f!sk&f9!sS%:!sS&!sj'<!s=%<!sj8;!sj&6!sS&>!sS%?!sS&1g008cS1Eg009CS1FO1Q12Q1F!w$$9oS1GQ11f1O2S1Hg00:MS1I!wG':kS1Jg00;OS1K!s;'<:S1Lg00<YS1MQ1Mg00=9S1Ng00=YS1OQ!sQ&Q1LQ!sG$Q!sB$>=S1P!t^%>hS1Q!xF$6O2S1Rg00?KS1Sg00@2S1T!sA$:O2S1UO4g00@US1VO7S1Wg00A5S1XQ1MO1Q1WO8g00AW!tA,NO2S1Yg00B9f0f2g00BkS1Zg00CES1[g00CeS1\!yK$DES1]Q!s;$D_f0f2O2Q1\O3dg00EK!tn%f1O3O4S1^i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB012!{&%!wd$0!x/'f1O2pB1000pB1123f0!xA,?O2O1f9O2i247__arith!s}$4i252H2!s{$5i262H!t/%6f1f0O2n20010!s#$12!s/&i272H0!sL$7i281H!s1$8!sW?94cstr!t?$9!{D+EjS1_f5O!y?$`eQ1`g00GDS1a!xB%GbS1bQ1_g00H?S1cQ11f8Q!s-%7Q1E!wf$O3O3S1dO1Q1_f6!sr%e!v;$]Q11f0Q1bQ18!}]$!}U&fQ1_f7O1O2O3i2:1z!u5$:g00H_!s\%!sZ$Dg00IJS1gQ1gg00IiS1h!sg%iO1S1j!vz,!z0$kO1S1lO2S1m!se$fQ!s4%nO3!s{'nQ1nO3g00JH!#40$!s?%O1!tw$i2;1x!tY$;!s>-!v$%Jm!uE&1f0O3O1i2<1y!sR$<!sX'mQ1ng00KK!t%'!s%/b!t0$!sQ'!s19b!sS'Z!tB%L!tM,LTQ1b!xM%O4O2i2=1m!s]$=i2>1n!s1$>Q1jQ1fg00M8g00M]S1o!tP-D!s%$!tH9o!tB%Q1Df0O!{&$!s>%i!vd$!sA%fO2O<Q1l!s%$!s9%lO2OB!vt%!s9'n!sL%AQ1k!#6D&!sN$!#5N+8!#4y$8!#4y%!x\+f!x=,8!#5T$S1pQ1pO3f!|l':!sa%;!sa$S1q!s{,=O2S1rQ17f=!s~><!s~'sQ1sO3f7!sd&!sW$7f@!s~&t!sa$EQ!#6U-Q1HQ!#6A%Q!#5d8Q!#5_&N<S1u!si$Q!vW'S1vQ1UO3S1wg00N_S1xQ1wO4Q1VO7Q1YQ1^!#41$!#3}$!#3t$!wK$!#3l$!uC,f0O2S1yQ1yO3!#3j4@!uW$!sf%4!sf$5!s+$!#3Q=!sF$7!s+$!#3F=!#3>$O4!}T/!tB%Q1dO2O!x{%!|l$e!sJ'e!wE'!~t+z!sD$_g00OFS1{!sd%f6O3O1S1|g00Oc!s7%2O6!sl'|Q1zO3Q1Zg00Q7S1}g00RUS1~g00T3S20g00UBS21f:Q!sy&cQ11f9Q!#4]'!#4U+f7O3Q16f6f5f4O7O1S22!yC&}g00VVS23Q22O3g00X4S24Q1}Q23!sD%XPS25g00XjS26g00YDS27Q27!zD$]g00ZcS28!sX$8f1g00\DS29g00]dS2:Q20Q21f=!ts0<!s-&;!ts0:O3S2;Q16f9f8f7O7S2<O2S2=g00_5S2>Q2<O1g00`VS2?!s3'b6S2@!s3'cTS2A!s3'e5S2B!s3'fVS2C!s3'h6S2D!s3'iYS2E!s3'k9S2FQ2:Q2<O2g00l[S2G!s6-n;S2H!s6-o[S2I!s6,11=S2J!s6-2_S2K!t'&14@S2L!s3'5`S2M!sP-7AS2N!s6-8dS2O!s6-:HS2P!sc';hS2Q!s3'=GS2R!s3'>iS2S!s3'@IS2T!s3'AlS2U!s3'CMS2V!s3'DlS2W!s3'FMS2X!s3'GoS2Y!s3'IOS2Z!s3'JnS2[!s3'LMS2\!s3$n0112;000P0!s#bg01MmS2]f0O1O3S2^!zm'1ONS2_g01PlS2`g01RIS2a!sM$1S2bO1S2cg01SeS2dO3S2eO2i2?2q'!~K$?O2Q25Q26Q!{'+2^!{1%!{%$cg01UCS2f!#<+&g01VaS2gQ2bO1Q16O3O2S2h!#8{%!su$6Q10Q10!s/$!#<L&!{x+2Q29Q!{n+>!{n0=!{v,!{n-;O3S2iQ16f:f9f8O7S2jO2Q2>Q2jO1Q2?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&!{>%!sq$G!s1,H!s1,I!s1,J!s1,K!se&L!s-&M!sA,N!s1,O!s1,P!sO&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-$!z$mQ2]Q20g01XCS2kg01YZS2lf0O2S2mf1Q2iQ1f!wR'O1S2nO3i2@2d!#?q$@O2i2A2z!yv%AO2O2!y3&=!#@a&1[8S2oQ2`Q2a!xw&;!xw0:!#7d+!xw-8!#7\$7f6f5O7S2p!#O9%2q!#>$+8g01\VS2r!#E?+O1S2sQ2qO3Q24Q11Q2s!s+$!{\1!zb&[Q28g01];S2tf!#L3%2u!xz%g01]XS2vQ2jg01_5S2wO2O2S2xg01`SS2y!sc%aoS2zQ18Q1=O1S2{g01cMS2|!wn$O2S2}!t6+diS2~g01eGS30Q2tg01eeS31f2Q1fO2!tN$O1!s?%fCS32f0O1Q18Q2r!s%0!#Ra'!s5+2rQ1<!#RT&!s$5S33O2S34O2!x]$vg01gbS35g01iAS36!w]&?!w]0>!}^,!w]-<O3S37Q16f;f:f9O7S38g01j`S39Q39Q1[g01lAS3:!u>%maS3;g01o@S3<Q2aQ38O1S3=O1!#3W$2S3>g020]S3?Q3=!ud0!x@+3@O1S3AO2Q3=n!#@6&20000g022>S3BQ16Q1\!s+$!t{&4S3CO2S3DQ3Bg023^S3EQ2`Q3DO1O1g025=S3F!sX$cQ11Q31Q!w79!tK%G!vj,HO2!sZ+g025]S3I!sb-1<O1S3JO2S3KQ!sS%!#MJ,3LO4O2O2g026=S3M!#HJ$g027`S3NO2O1S3O!yH'29>S3PQ2tQ!y;%8!v1%!y@%Q!yZ&29[S3QQ1bg02:;S3Rg02:[S3SQ3Jf0O2Q3JO2Q3KO!sg$3GO1S3T!z++S3U!y+$g02<=S3VQ35Q38!~^$3Wg02=YS3X!sO%Y!te%!tF%Q3S!t^$;O1S3Zf0!u:$?ES3[!sS%\Q2]Q3VQ!sk$@dS3]!#D`$!sh%Pg02BRS3^Q3AQ1bQ3SQ3Zg02BoS3_Q!sv%S3`!u3&S3aO2S3bQ3^Q3;Q3<Q1[Q3:Q3>Q!yK%3a!y16S3c!y{$3aO2!{_%!uT&6Q38Q3cO2Q3`!u,$DRS3!#FO$2]Q35!|/$2F=S3e!sS%g02G[S3fg02I<S3gQ3cQ3R!wU'!t/$S3h!vq'2g02J\!zO'!xi'S3iO2Q1[Q1}!x>%Q3!tN$1!#S,&>!ys%j!xL'2lQ2f!uH3kO2Q3M!s^$S3lO2O1!sH-10!s4/001S3m!s71!sS1g02L>S3nQ3WO1S3oi2B1b!#9P'21112B1012B!sk1Q!#?}'3pQ2e!#>J-!#6c03pQ!#>iH!y&$2tf!up%S3q!#<|&vQ38Q!#6v$Q2y!sL$zQ2{Q2|Q38!{o%!sb%~!zS'1f3!#6J/!#5J+!xi&!#5@$@!#5@/?!#5H+!#5@,=O3S3rQ16f<f;f:O7S3sQ!#5;&Q3:!t>$!zL$2aQ3sO1S3t!#5+,u!zZ$tQ!#4e$t!x81Q!#4J$vQ3BQ!#4E%v!xn%wQ!#4C$!#3-&Q!#3%&Q!~|'x!|S+!uh,!~w2U!{V0s!|\%yQ!~#'z!sh'!}[+yQ!}V2Q!||6!uH+a!uH6S3{!||<sQ3{!||&Q!|w2Q!|r&sQ3fQ3gQ3{Q!|X-Q!|C$!{\%!{TF|!{T?Q3nQ3yO1S3}!{JH!y@$mf1Q37Q1f!#;4&O1O3!#A/&!#A%3:Q1Zg02M_S3~Q2|!z&&<!z&0;!#A'+!z&-9O3S40Q16f8f7f6O7S41O1S4!#Q_%3~g02O;S43g02PWS44Q40O1g02R1S45Q1_!s6$!xl%16!s%%O5Q42!#A=$3~Q43Q44Q2;O1S46Q!sZ%2;!zl'47!s]-S48Q3~!#Ai8!}<-f!}68Q2s!#XL$49!#9X&4:!}=$S4;Q!z{4!sU$!z|'S4<!t]&=!{&$S4>Q3zQ!xFAS4?Q!xA9!#4W+4@!#4W?4@!#4WH!us/2!us+4;!#3g5A!xc0@!#3o+!xc->O3S4AQ16f=f<f;O7S4B!#3g;4BO1S4C!#3g+4DQ3?Q4C!#3g$4C!#3g64E!#3g+4EO!yi$F!#3gA!uL'>!}z,4Bf0O2S4G!#3H%!#3E24G!#3EE!t~,a!t~6S4H!#3E:4BQ4H!#3E@4B!#3E%4H!#3E[!yzAIQ3nQ4GO1S4J!z&:!#37+rQ1f!#9'&O1S4K!#3:=BQ1aQ2yg02RN!}[$!}S$47!#:d%b!}K$!|^$LQ1bQ3R!}}%!xr&M!#8?%!s<+!sV%!|_,NO!#Ay$O2Q2{O5O1!{'$!~8<f1Q!|]GO!|]AO!|]Nf2Q4IQ!vs:!vX@>!#hM%4M!#5{$11f<Q4M!#O_&f=!#O^@Q2~Q4!|r%2!#5t%3rO1S4P!wG$5Q1_!s7$!#6S%!wI$QQ!wL'!#P<%!w@&3rQ!w03S4RO1S4SQ33!{8'!#3%'!#?-%!#><$!#>/&!#KL'4SQ!#K%/Q3I!s:$JO2S4T!#Jp3!}|+Q4R!}}53PQ4=!#7C&Q!yX&3SQ3JQ4R!u$&Q4TO2Q!#J2,!#>|0!sO$S4U!~[2!#I{&3Z!sp&[!}P+VQ4U!~p5!#Ib/Q3_!s`'S4V!tW&S4WO2!#?];!sC%!#?]-100S4XO1O1!sC$!#?]44XO2Q!t,%!#?]@4X!#IG-!ss&!#3K-!#I/14VO1Q!#Hz?!wY&VO1!#4#?!s4B!}&-Y!}&AY!#H:O!{a44AO1S4Z!{a,4A!{a1[!{a,2!{a/4A!{a6\O1S4]!{a7!#;$$!#:6$!#:%'!{a,]!{a6]!y2&^!{a?\!{aQ\!{a+^!{a=4B!sO$S4_!{a>\!{a4_!{aJ!t%$!#RA'4a!{a5!#;y'4!#;y3!{a$b!{a%!#;y8bO2Q4!#;yFb!{a0a!{aD`!{aJ`!{ad!#<@'4AQ1f!#A\&O1S4c!#HTAQ11Q44Q2i!z[$S4d!#8q-d!#8q[ZQ!{n/@!#<s%e!#8^$!{h0fO1S4g!{hVg!{h6g!y9&h!{h?f!{hQf!{h+h!{hA!~\$i!{h>f!{h4i!{hJ!t%$j!{h+k!{h?k!{h8l!{h%k!{h8lO2Q!t,%!{hBl!{h0k!{hDj!{hJj!#8Kkm!#8K@m!#8K`!#Kq-A!#Ky+!#Kq,?O3S4nO1S4o!#8q,n!#KR'p!#8t%q!|+,A!sA&r!#9%$!|+0sO1S4t!|+7!#MT$BQ4nQ16f>f=f<O7S4u!#M-<uO1S4v!#M-,w!yI$v!#M-%v!w`1!#M-%x!#M-,x!#M-$y!}A4t!}A6t!zj&z!}A?s!}AQs!}A+z!}A>u!sO$S4{!}A>s!}A4{!}AJ!t%$|!}A+}!}A6!vv'!sC$!vv0!}A$~!}A%}!}A5uQ4~O2Q!t,%!}A9u!}A'~!}A0}!}AD|!}AJ|!#:'mnQ1f!zY'O1S50!#:'F9!#9x&Q16Q49!#tM'16!#9zD30Q2uO1Q2tQ1bQ!|`%@!|`&S51!|V$S5!#9_3!|C$!{Q%!{D551!{D55!#:c$S53!{D?3Q4oQ!~H%51!~/%54!{X-S55!{[E54!{['53!{[/S56O1S57!{a254O2S58!#cH&59!{d6!sy%!{d/58!{dI!t+%:!{d'5;!{d>!sC$!{d45<!{d$5;!{d75<O2Q!t,%!{dA5<!{d/!ss&!{d>5:!{dI5:!{dES5=!s73>!#:,:5?!#:,?5?!#:,Q30Q3q!{F+3RfB!uG%3RfA!{M+@!#8}<C!#:`/B!#:h+!#:`,@O3S5AQ16f?f>f=O7S5!#_S<5BO1S5!#_S,5DQ3?Q5!#_S%5!#_S75!#_S,5E!#]d$!}&2@!}&6!~#%S5F!}&B4Q5AO1!#<l+5!#N_/!}D$@!}D&G!#9vO5G!}A+F!}A&S5H!#9y%S5I!{7/5B!sU$S5J!}A+K!}A7G!}A4J!}AJ!t+$L!}A+M!}A5!wR+!sC$5!#DB25N!}A%M!}A45BQ5NO2Q!t,%!}A85!#DB&5N!}A0M!}ADL!}AJL!}AGO!#:&J5AQ1f!{8'O1S5P!#:&F<!#:&+!#<X&<!#:/+!s9&!#:4@3PQ2uQ!y3$5KQ!u#3!#31,Q!#31@Q!#31N3PQ3q!#A{9!#FG3C!~m,!~e-AO3S5R!|V0R!|V3!#42$C!#42'B!#42'S!|o&T!|@'3IQ5S!#FZ&!|H%U!#CC5!#4U$DQ5RQ16f@f?f>O7S5VQ5!sY$W!#CY<!t9%!|X0W!|XJ!t%$X!|X+Y!|X5!#5I/VO1S5Z!#5I'!|r$ZQ!s]$5Z!|r3[!|r%Y!|r5VQ5[O2Q!tG%!|r9V!|r'[!|r0Y!|rDX!|rJX!#CsR!|a0RQ1f!wj'O!#x=?g02SjS5\!zK7!#V%,!#Uw$?!y\+]!y\&^!wb+_!y_$!#^#%5`!yb+a!u`$g02TLS5b!}j&!s<%3Q2t!s1&2S5cO2Q56Q1[Q!sM,H!sM&!}{>0f!yn,!ze+F!|U0E!s-&D!|U0CO3S5dQ16fBfAf@O7S5e!#:D&d!|l0dO1S5f!|o7E!|o+D!|P'!v6%gO2S5h!#9W'i!{}7g!{}&S5j!|$,h!|$J!t/$k!wD+l!|$BeO1S5m!|$1mQ!s]$5m!|$3n!|$%l!|$5eQ5nO2Q!tG%!|$9e!|$'n!|$0l!|$Dk!|$Jk!#9tFo!#7s;!$1f@5!$1fO30f3!z;5G!z;0F!zC,!z;-DO3S5qQ16fCfBfAO7S5r!z;'q!z;0q!#8%8F!z8+E!z81sO2S5t!z8+u!z87!sJ$v!#7:1t!z8J!sc$w!z8+x!z8BrO1S5y!z81yQ!s]$5y!z83z!z8%x!z85rQ5zO2Q!tG%!z89r!z8'z!z80x!z8Dw!z8Jw!z8G{!#7==qQ1f!x_'O1S5|!#7@8f!$^8&!#<w$3S5}Q5\!#Xo&!#>d3D!#>l+!yx-BO3S5~!ya0~!ya9D!ya+C!ya060O2S61!y=$!#7:+!s7%3Q2t!s1&2O2Q5j!#7^0v!sJ&!#7^RJ!uO0I!s-&H!uO0GO3S62Q16fFfEfDO7S63!v4&62!uf/!s4$!uf6I!uf+H!uf14O2!{j&S65!{mB64O2S66!{m'67O2S68!{p?63O1S69O1O1S6:!{s+69Q67O2Q69!{s26;!{s$67!{s463Q6;O2Q!tM%!{s863!{s&6;!{s/!ss&!{s>66!{sI66!{s7S6<!#6w:6=!#6w?6=!#6wdK!yT0J!y\,!yT-HO3S6>Q16fGfFfEO7S6?!yT'>!yT0>!yT9J!yT+I!yT1@!yT-A!yTC@O2S6B!yT+CO2S6D!yT@?O1S6!$4n$6F!yT,EQ!sc%GQ6E!yW3!$3U$6C!yW5?Q6HO2Q!tP%!yW9?!yW'H!yW0!t;$I!yZBB!yZCS6J!y]&BO1S6K!y`7L!#6G<6>Q1f!x/'O1S6M!#6GA!#69:G!#=;+!y:-EO3S6N!x{0N!x{9G!x{+F!x{/O2Q3[O3S6O!#Qe%!x5+!zg%I!tS0H!t[,!tS-FO3S6PQ16fEfDfCO7S6QO1!xn%RO!#R[&3AQ6R!#RV'3AQ!#RQC!#jZ8!v84K!|T,!tc-IO3S6S!v80S!v89K!v8+J!v81S6!#Q0&S6UO2S6V!{]4uQ3?!vK,LQ6SQ16fHfGfFO7S6WO1S6XQ!sd%YQ6X!{^3!#Oh$6U!{^5WQ6ZO2Q!tQ%!{^9W!{^'Z!{^0!t;$[!{^BT!{^E\!{^&TO1S6]!{^5!#6/,^!#6/@^!#VuR!xgIL!xo,!xg-JO3S6_!xg0_!xg9L!xg+K!xg3!$+W'6aO2S6!$Mt4q!xg0MQ6_Q16fIfHfGO7S6cO1S6dQ6aO2Q6d!xd3e!xd%!$+x46cQ6eO2Q6!$+x<6c!xd'e!xd0!$+xC6!$+x&S6!#P/$S6g!#;{=!$+~7!#50/_Q1f!uh'!#Th@Q3PQ!#?X$6:!#=o'[Q1ZQ1[!%0h$]!vv$PQ!#9P$6F!#8Y%f0O3!sP$!sF+!wP-6d!ve-!sP$!#3U<f!w-1!w|%O!yd0N!s-&M!yd0LO3S6hQ16fKfJfIO7S6iQ2aQ6iO1S6jO2!z\06h!z60h!z69N!z6+M!z63!#Qd+S6l!xi4i!xi'j!xi/!|6+6!#Sk&!xyD!#Qw&S6m!~_<!xv&k!xv:!~Y'n!~YAn!~YNf3!wk6P!wk0O!ws,!wk-MO3S6oQ16fLfKfJO7S6p!wk$pO1S6q!wk3o!wk0o!wk9O!wk+N!wk3r!}S=p!wh'q!wh9r!whKr!wh+s!whCr!}`DoQ1f!v9'!}`;i2C2EWpB112C!#?s%!}$%!#;;,6X!#:M,S6tQ1\O3g02ToS6u!}16!x<5N!x<0M!#7o+!x<-KO3S6vQ16fJfIfHO7S6w!x<$w!#pw$!x9/v!x90v!x99!$N5'fL!x93x!x9/!{9'y!{9-S6z!{<6y!{<I!}y%!wM+hQ1f!#3M&!wM9g02UIS6{Q27Q6z!#8f0d!#8f-S6|g02UcS6}!w2,6|O1S6~Q6~!$~O%}Q2_!$wp%6|!#Bp$Q2dO3Q1Z!tm$~O2Q1Z!sN$dO2S70O4O4!tf&C!xq&6tQ3FO3Q5\Q!#9-%!#Sg,!s7$3Q6gO2!zz-x!#?B/!#St-!#3u$!#7O9!|Z2!yG%R!yG0Q!s-&P!yG0OO3S71Q16fNfMfLO7S72!}>&2aQ72O1!}C8!y_/71!y_/71!y_9Q!y_+P!y_273!~7+S74!~:1S75!~=%f!}|>73O1S76!zH177!#6[?77!$ThI!vw7S!vw0R!w#,!vw-PO3S78Q16fOfNfMO7S79!vw-9O1S7:!vzE8O1S7;!v}-!s7$<!w$7R!w$+Q!w$3=!w$->!w$3?!w$&3!w$>=O1S7@!#7]&!}L'78Q1f!uV'O1S7A!#N_A!#77$3S7Bg02V>S7C!{2?75Q2lO2Q76O2S7DO1S7E!xO-F!xOAF!xO0S7G!xRE7?!t?&!u`%!uE5S7HO2S7IO2Q7CQ7GQ7IQ6{Q10Q7Hg02VXS7JfQ!vv&K!sA$!t6-!u4$!v[%Q7JfR!sN&LQ71Q1f!}7'!#54+g02X:S7MQ11Q3:Q7MQ39g02YXS7Ng02[8S7OQ23Q16Q2s!$iL%!ygC!zw/P!#>W+!zw-NO3S7P!~10P!~19P!z/+O!z/3Q!z/-R!$k7+9g02\VQ3A!s9+Q3Fg02^4S7SO6S7Tg02_N!sD+g02`lS7U!uG&6O5S7Vg02aJg02bhS7WQ16O1Q!s-'!s^-dH!v#'O7S7Xg02eb!tD,16Q7SQ!tB%Y!tk&7!wV$f6i2D1ii2E5s_hdri2F5s_wini2G5s_curi2H5s_tabi2I5s_bldi2J6s_holdi2K6s_bitsn0112D00017012E12F12G12H12I12J12Kf3i2L6h_modei2M6h_lasti2N6h_wrapi2O:h_havedicti2P7h_flagsi2Q6h_dmaxi2R7h_checki2S7h_totali2T6h_head!tR,9012L12M12N12O12P12Q12R12S12TS7Z!%40&2g@S7[O2S7\!}i&7[Q7[O3S7]!sJ%fL!#K:%1fLfL!#;V$11Q7!$'0+7<Q7<!%Ej%2hYS7^g02j5S7_fPfOQ45fNfOO2O3S7`!s[%7^Q7`Q7`!st%!$qy'!zj/T!s-&S!zj0RO3S7aO1S7b!zj'!s4$c!zh%1f!xI&5S7!$Rv%!t'%3~Q13!{~,!sd%45Q7c!{N7T!{N+S!{N3ef4i2U5br_ini2V7br!wx$i2W7br_nexti2X!s<$!y3$Y7br!y4,B00015012U12V12W12X12Y!tk$1Q7ef3!sLH2!sL?!uu&Q7!#@H%10Q7JfV!#4$%f!wz&0Q7fQ7f!wE&:Q7NQ7OQ2lQ!#3`-!#460!sJ'!#4+\V!s-&U!x@0TO3S7g!#4+/g!#4+8V!w\+U!w\1!#4%'!~J+O9Q7TQ7VQ7XQ!~M2S7hf6!}bDS7i!wT&!|\GjQ3i!tG?S7k!zK&!w1-!v}%7if7!t6J!sX,6!sXT5!sXT4!sXLj!s[,2!t5T1!sXT0!sXJO9Q3:g02kQS7lQ7h!uz/!xd:!sW%loS7mQ7h!uy/!sW@nMS7nQ7h!yH/!sW@okS7oQ7h!vN/!sW=!un$h!vH/!sRD0!sRDO7Q7k!#Lh$!zS5!~RmW!~Z,!~R-UO3S7p!~R0p!~R9W!~R+V!~R`q!~RHr!}BTr!}BTr!}BTr!}BN!sX'!#4jLs!s[,!}tSr!}tTr!}tQQ7lQ7q!}oIQ7mQ7q!}jIQ7nQ7q!}eIQ7oQ7q!}`Nq!}`Nq!}`J!#=57s!#9lA!#W~%0Q7JfY!{n&tQ7t!~T&!#AN6!}t2Y!s-&X!}t0WO3S7uO1S7v!}w-!s7$w!}z7Y!}z+X!#B+2x!wv&!#A%@x!#AOGx!#AOH43Q!u-%7w!#Db2!v7%7^Q7_fWfVQ45fUfV!#F7$yQ7y!%[@&Q1_!vE0[!s-&Z!vE0YO3O1S7zQ7z!s_'fWfWO3Q7]g031IS7{Q27g031gS7|!#7&|^!s-&]!tm0\O3S7}O1S7~!x4-}O1S80!x47^!x4+]!x4281!#73P82!#73F83!#73R83!#73R83!#73R83!#73R83!#73L84!s[,2!t5T1!sXT!#73S82!#73L82!#73L82!#73L82!#73L82!#73L82!#73GS85Q7Jf_!{2&6!#6D+81!#4|F81!#4|F81!#4|GS87Q7_f[fZg033FS88fYfZO2O3S89Q80fYQ7[O7Q!#3e-!#3M-84!#L$B8:Q!uZ%7~Q88Q80!#So38;Q!t:/S8<Q8<g033eS8!%#k$7i2Z5q_retpB112ZQ27!s>%!s5%f0Q7[O1i2[1fpB012[Q7|Q85Q86Q87!t''O6S8>!s?$!t`$!tD,O6S8?Q7{!sy/Q8>Q8?!s%$!tQ$!sA-i2\5q_ou!tZ%\S8@!s_1@f0fZO1!tW;O5S8A!tU5O5S8BQ7{Q8@Q8AQ8B!s%$!tJ$8@i2]4q_in!t1$]S8C!sL$Cf0!#9?2_!#7X+!#7P,]O3S8DO1S8E!tf:O4S8F!tc2O4S8G!t`$CQ8FQ8G!s%$=Q7^Q8Ci2^4q_ob!t`$^S8H!sL$Hf0Q7_f\f[Q88fZf[O2O3!tA7O3S8I!t>/O3S8J!t;$HQ!s@07O3Q8JQ8=Q3~Q8Hi2_4q_br!tF$_S8K!sW$Kf0!#?r88D!#JB'8E!#:36_!#:3'^!#:32L!}CHL!}CHL!}CH!vH4O2S8M!v'+O2S8N!vB$KQ8MQ8N!s%$=Q10Q8Ki2`3q_z!v6$`S8O!sK$Of0Q7Jf`Q3iO2!t+1O1S8P!t%%O1S8Q!s~$OQ8P!s%$Q!w7$:Q8Oi2a4q_s!{S%aS8R!sL$Rf0!#?Ud8L!#>5QS!#>5GT!#>5ST!#>5ST!#>5ST!#>5ST!#>5K!sX,!#>2RT!#>2ST!#>2US!#>2MS!#>2MS!#>2MS!#>2MS!#>2MS!#>2G!}2/7|Q1ZQ8RQ7|O2O6!|x+!~T':f6O!s$$!~:+!}F$6Q86!#ef%86O2!sI,3~Q8H!~i$7Q8;f4!s@,7^Q8CQ8JQ89Q89Q1Z!s8$9!sc/11Q8@Q8GQ80Q80!#k`%80!sI2!#:~/BfYfY!#lH%Y!sO227Q8?!#lo$Q7\O6O6i2b2H!&5J$bi2c2H!&5\$ci2d2H!#td$d!s+$!&5n%!s+$!&5T&0!&68%!s0`Q1]Q27!#}&5QQ7PQ16fMfLfKO7S8U!#|\+8UO1Q7RO!#{?08V!#x<$3MQ7QO1S8WO2!ss$kQ2lQ7ZO2Q7K!s|$f!s|'O3S8XeQ8X!tU&7D!sW-!#67E74!#5rF!#5oE!#3TKO2Q!#yW33Q7{!$$j5!$$-'7:g034BS8Y!#85&g034dS8Z!#Pi27;Q88Q88Q!$#x/8Z!uE$fO2S8[Q8ZQ8Y!$$'&8Y!$$'38!%K$&!#91%!wg+!wd+8\O1O2S8]O1S8^Q8^!#|5&!w>M>!w>~!w><JfS!u?%!$%^/S8_O1Q8=Q27Q28i2e1q!}C$e!wY$7Q28!s5%f0!{L6T!#DO/S!s-&R!#DO/QO3S8`Q16fPfOfNO7S8a!{r-aO1Q!xH,Q!xC544Q8`O1!xH&1_!s4%!xM-!xB'S!xB+R!xB3b!xBDb!$<$$!#6H%2]Q2]Q1Z!uw/Q2]!#6Q&!s<$Q2]Q8]Q8_f0O6O6!#3\2!$6>$O3i2f2ED!sD$ff0!zz$5CS8cQ7BO1Q!$,HDf!$,H%!$2k-8d!$,B?8d!$,B,S8eO2S8f!$,EHf!$,E>O2S8gO2Q6uQ8fQ8gQ!$:<$8e!sg&8V!sg%8WO2S8hQ!$:/-8hO1S8iQ8iO3Q!&9n+!$:2&8!&OQ$8jO1Q2fO3S8k!#]d%2gQ!s<$16O3S8lO2!$:P%8iO2Q6}Q8kQ8l!$:Y&f!sE%1!y6%!wI$!wK$!wE,i2g1ri2h1en11212B12g01!%cB$h1112>!x,$B!s+$g!s^$C!|r$B01!$B,$!xQ+C!sP%!$W`A!$^_43FQ!$^768m!$^7=8m!$^7I8mQ!$^#36JO2Q!$]E6!yh-!$I2@8n!$TeQ!$Xn43FQ!$XE68o!$XE=8o!$XEI8oQ!$X536\O2Q!$WS9!$Bg+SQ1f!$ZC&O!$G69eQ6:f0O6!#>1%!x^86<!vk-!$wT@8!$wTI6LQ!$aY:e!$nc@Q1\O1Q65Q!$iO<8q!trAq!$iOP!t@&AQ!$d/3!u9<i2i2EC!s9$if0O1Q8cQ6OO1Q!$J^765!u2-r!$Hd-8s!u56r!w%JA!tn:!#51&s!zN&6Q!#:%%6!$9A/6!$9A9!%<s$Q3RfG!#:%0Q3]O2S8t!#5r0tO1S8uQ8u!$H{48t!$H{48uO2Q!$Hp&!xxB3F!xxDv!xxAv!xxR!t@%!xxO!xr,!#7:F!{aG5iQ!%&'<8w!ugAw!{aW5uQ!$|33!${p:ei2j2EF!s9$j!{a'5}!{a;5i!u2-x!{a0y!u56x!u5I5u!tn:!{a'y!$tT/EQ5~Q16fAf@f?O7Q60O2Q3XO2S8z!{31zO1S8{Q8{!{36z!{36{!{3R!xJA|!xJA|!{3W!xJP!xD,!{3dPQ3FQ57O2Q59Q!%OL2!uj-}!ujA}!$k9RF!%DM<!%E}:eQ4<!#;iB!t/%!%PD$!|B$2tQ5!%srU5!%sr25`!%N@=5^O1S8~O!%Mm:5cO!%jX25^O2S90!%3T&9!%Ce7^O!%Ce190!%3QI!t+$2!#KX%S93O!%j[<!sC$!%j[394!|S$9!vW+!#Aj'4BQ94O2Q!t,%!%j[@94!#dg-!ss&1!$bf<92!%&BH92!%37E95!sE?!{B,96!{B@96!{BO!z9-52O2Q55Q!%Xy3!%aJ:eQ49!{GL!%kl/PQ!&,T-?!#>X'>!#>X-S97O1S98!&,KT98!%WA498!yr&9!|#>97!%VkO97!zp&Q99O!&,K>97O2S9:!%M0<!sp%!|I0:!|II!t%%;!|I+<O!&,K<!sC%!&,K29!&V}$9<!|I43sQ9=O2Q!t,%!|I8!&,K'9=!|I0<!|ID;!|IJ;O!%s~i9>!|FA>!|FR!{8+5^O1S9?!#7\T9?!zf6!%Mq$S9@!zf;!#7_=!za+5_Q9@!zQ491Q!#3kA!&#r:eQ44Q37Q4NO2!~Q-!&#|$16!s;0!&QL$48O2g035\!s3$6Q!&G{%!&zM&;O2S9AQ!&z`%7Q3JQ2{O2Q15Q2{!s1$O2S9Bf5Q!&zs$>!&z8$9C!si,@O2S9DQ1tQ9Bf:!s;&BO2S9EQ17fC!sX&!%20$!'2>/374S9G!vv$!&zq&g037R!&zs8!&{2=!&{#%3J!ub$86!s6&2{O2S9H!&z|'!sh?9HQ1SQ!sS+!&{S<Q9Bf!s7%!&zvo!{a$!wO%5Q1f!#O'%2i!#O'%O2!wI%!w?%!w5%!sO&pO2f:Q9EQ9F!|/'cQ1Fg038]g039IS9IQ11g03:!'6o$3:[Q11Q!$`z%!vQ$;<S9J!sa$iO2O3Q!sX$Q!s9&gQ1h!zv%!s6%hO2O3O3g03;e!|$&FO1O3!xG-<QS9K!si$!',Z$GQ11f2O2f2Q!x_&O4f1!s2,!'$`+J!xkVUQ1xQ!'$x%vQ!'7G%!{@$LO3!xl+!'7<&!t0WR!y3$L!sr4!s[@vQ1Sg03<o!ts'R!t\+O8O8!'&L@i2k4__x!s4%k!xG']Q!'46'ff1!wq$!|~%2!}j%!yO$!&;R%O!'7g+!'7m'!s+$kf0Q1_fCO1Q5ff<f=O4!{6uO6O6Q2|Q2<O1S9M!#@-H3F!&_K+2<!&_K%S9N!&_N/9MO2S9!&h]%!&RG3j!%q6;2jO1S9PO1!|a&S9QQ3?Q9P!%q6$9P!#;=0!%q6$9R!%q6+9R!sb$!&^IA9S!th'!&Qc,2jf0O2S9T!#I/'U!ui'!&Qf&9T!&QfE!u%,a!u%6S9V!tp%!%6q42jQ9VO!&Qf?2j!#?%&V!&^,\9W!s71!#:v13nQ9TO1S9Xn0!&fQL9!&E=@9!&E=O3FQ2x!yg'}!y\,!&oG&Q4>Q3YQ!&ht@Q3o!u7Gn!#dQ;!&yq&41!#Vu$S9Z!#I9ItQ9Z!#C2%!|9'41!&h^6!&`6$!#J|,!#Cz$!&{<+!}P$[!tL%\!$?D%!#r+$!&ho4<!|e9!se%!|]&]!zZ$[!|]&[!|]8^!|]-^!|]F!{s,!u4%9\!$sr'!#F0%!&g~02<!|w%_!&[\99_!|tG!u@+a!u@6S9`!|t<<Q9`!|tB<!|t'`!&[\w!|q$_!sf$!|nMa!|nAa!#H`Ot!wk$6O2Q!#7_'!#7T'!zG5!#77$S9b!z?5!#6H'!xl,b!xl89UQ!#3~A!#3vI!#q2'2;Q1f!':S&O1S9c!#oSO!'2~$4!#Q5$!w''!#{_@9d!%/LI=Q!t[;S9eeQ9eeQ1~Q2pO1!#3WAg03=RS9fQ2:Q2p!ty0g!tyAg!tyI!t%%!u|&!vy+40Q1f!&mh&O!#u,:i2l4Hlen!u6$li2m2H!'OY$mi2n3Hb!$%D$ni2o3Hb!#?y$oi2p3cap!s3$pi2q3put!s3$qi2r4obu!$LS$ri2s4res!sB%si2t2!su&ti2u2!st&u!s+$:o").
Qed.

Print Assumptions zr_zl_entry.
Print Assumptions zr_bad_absorb.
Print Assumptions zr_dictid_absorb.
